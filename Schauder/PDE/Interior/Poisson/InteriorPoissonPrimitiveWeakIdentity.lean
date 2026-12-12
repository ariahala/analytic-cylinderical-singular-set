import Schauder.PDE.Interior.Poisson.InteriorPoissonPrimitiveBounds
import Schauder.PDE.Interior.InteriorWeakDivergenceAECongruence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

namespace Schauder

open Filter MeasureTheory Set
open scoped NNReal ContDiff InnerProductSpace Topology

private theorem poissonPrimitive_continuous_compactSupport
    {D E : Type*} [TopologicalSpace D] [NormedAddCommGroup E]
    {B K : Set D} {U : D → E} (hB : IsOpen B) (hK : IsCompact K)
    (hKclosed : IsClosed K) (hKB : K ⊆ B) (hU : ContinuousOn U B)
    (hzero : ∀ x ∉ K, U x = 0) :
    Continuous U ∧ HasCompactSupport U := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ K
    · exact hU.continuousAt (hB.mem_nhds (hKB hx))
    · have heq : U =ᶠ[𝓝 x] fun _ => (0 : E) := by
        filter_upwards [hKclosed.isOpen_compl.mem_nhds hx] with y hy
        exact hzero y hy
      exact continuousAt_const.congr heq.symm
  · have hs : Function.support U ⊆ K := by
      intro x hx
      by_contra hn
      exact (Function.mem_support.mp hx) (hzero x hn)
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hs hKclosed)

private theorem poissonPrimitive_integral_line_derivative_eq_zero
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (e : EuclideanSpace ℝ (Fin d)) (Q R : EuclideanSpace ℝ (Fin d) → E)
    (hQc : Continuous Q) (hQk : HasCompactSupport Q)
    (hRc : Continuous R) (hRk : HasCompactSupport R)
    (hderiv : ∀ x t, HasDerivAt (fun s : ℝ => Q (x + s • e)) (R (x + t • e)) t) :
    ∫ x, R x = 0 := by
  let D := EuclideanSpace ℝ (Fin d)
  let J := Ioc (0 : ℝ) 1
  let μ : Measure ℝ := volume.restrict J
  let G (z : D × ℝ) := R (z.1 + z.2 • e)
  let S : Set (D × ℝ) := univ ×ˢ J
  let K : Set (D × ℝ) :=
    (fun z : D × ℝ => (z.1 - z.2 • e, z.2)) '' (tsupport R ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := by
    apply (hRk.prod isCompact_Icc).image
    exact (continuous_fst.sub (continuous_snd.smul continuous_const)).prodMk continuous_snd
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioc
  have hGc : Continuous G :=
    hRc.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have hGK : IntegrableOn G K (volume.prod volume) := by
    first
    | exact hGc.continuousOn.integrableOn_compact hK
    | exact hGc.integrableOn_compact hK
  have hz : ∀ z ∈ S, z ∉ K → G z = 0 := by
    intro z hzS hzK
    by_contra hn
    apply hzK
    have hzJ : z.2 ∈ J := hzS.2
    refine ⟨(z.1 + z.2 • e, z.2), ⟨subset_closure hn, ⟨hzJ.1.le, hzJ.2⟩⟩, ?_⟩
    simp only [add_sub_cancel_right]
  have hGS : IntegrableOn G S (volume.prod volume) := by
    apply (integrable_indicator_iff hS).mp
    have hi : Integrable ((S ∩ K).indicator G) (volume.prod volume) :=
      (integrable_indicator_iff (hS.inter hK.measurableSet)).mpr
        (hGK.mono_set inter_subset_right)
    apply hi.congr
    apply Eventually.of_forall
    intro z
    by_cases hzS : z ∈ S
    · by_cases hzK : z ∈ K
      · have hz : z ∈ S ∩ K := ⟨hzS, hzK⟩
        rw [indicator_of_mem hz, indicator_of_mem hzS]
      · have hn : z ∉ S ∩ K := fun h => hzK h.2
        rw [indicator_of_notMem hn, indicator_of_mem hzS, hz z hzS hzK]
    · have hn : z ∉ S ∩ K := fun h => hzS h.1
      rw [indicator_of_notMem hn, indicator_of_notMem hzS]
  have hprod : Integrable G ((volume : Measure D).prod μ) := by
    have hm : (volume : Measure D).prod μ = (volume.prod volume).restrict S := by
      calc
        _ = (volume.restrict (univ : Set D)).prod (volume.restrict J) := by
          rw [Measure.restrict_univ]
        _ = _ := by
          first
          | rw [Measure.prod_restrict]
          | rw [Measure.restrict_prod_restrict]
    rw [hm]
    exact hGS
  have hline (x : D) : (∫ t, R (x + t • e) ∂μ) = Q (x + e) - Q x := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hi : IntervalIntegrable (fun t : ℝ => R (x + t • e)) volume 0 1 :=
      (hRc.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable ..
    simpa only [one_smul, zero_smul, add_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv x t) hi)
  have hQi : Integrable Q := hQc.integrable_of_hasCompactSupport hQk
  have hQshift : Integrable (fun x : D => Q (x + e)) := by
    first
    | exact hQi.comp_add_right e
    | simpa only [Function.comp_def] using
        hQi.comp_measurePreserving (measurePreserving_add_right (volume : Measure D) e)
    | simpa only [Function.comp_def] using
        (measurePreserving_add_right (volume : Measure D) e).integrable_comp_of_integrable hQi
  have houter : (∫ x : D, ∫ t, R (x + t • e) ∂μ) = 0 := by
    calc
      _ = ∫ x : D, Q (x + e) - Q x :=
        integral_congr_ae (Eventually.of_forall hline)
      _ = 0 := by
        rw [integral_sub hQshift hQi, integral_add_right_eq_self, sub_self]
  have hswap :
      (∫ x : D, ∫ t, R (x + t • e) ∂μ) = ∫ t, (∫ x : D, R (x + t • e)) ∂μ :=
    integral_integral_swap (f := fun (x : D) (t : ℝ) => R (x + t • e)) hprod
  have htranslated (t : ℝ) : (∫ x : D, R (x + t • e)) = ∫ x : D, R x :=
    integral_add_right_eq_self R (t • e)
  have hμ : μ univ = 1 := by
    norm_num [μ, J, Measure.restrict_apply MeasurableSet.univ, Real.volume_Ioc]
  rw [hswap] at houter
  simp_rw [htranslated] at houter
  simpa only [integral_const, Measure.real_def, hμ, ENNReal.toReal_one, one_smul] using houter

private theorem poissonPrimitive_continuousOn_unitBall {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1)
    (F : EuclideanSpace ℝ (Fin d) → E) (M H α : ℝ≥0)
    (hα : 0 < α) (hα₁ : α < 1)
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖F x‖ ≤ (M : ℝ))
    (hF : HolderOnWith H α F (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
    let P (x : EuclideanSpace ℝ (Fin d)) :=
      ∫ s in (0 : ℝ)..⟪x, e⟫_ℝ, F (x - ⟪x, e⟫_ℝ • e + s • e)
    ContinuousOn P B := by
  let D := EuclideanSpace ℝ (Fin d)
  let B : Set D := Metric.ball 0 1
  let P (x : D) := ∫ s in (0 : ℝ)..⟪x, e⟫_ℝ, F (x - ⟪x, e⟫_ℝ • e + s • e)
  change ContinuousOn P B
  have hPform (x : D) :
      P x = ⟪x, e⟫_ℝ • (∫ s in (0 : ℝ)..1, F (x - ((1 - s) * ⟪x, e⟫_ℝ) • e)) := by
    let a : ℝ := ⟪x, e⟫_ℝ
    let f (s : ℝ) := F (x - a • e + s • e)
    change (∫ s in (0 : ℝ)..a, f s) =
      a • (∫ s in (0 : ℝ)..1, F (x - ((1 - s) * a) • e))
    by_cases ha : a = 0
    · simp only [ha, intervalIntegral.integral_same, zero_smul]
    have hline (s : ℝ) : F (x - ((1 - s) * a) • e) = f (a * s) := by
      dsimp only [f]
      congr 1
      rw [sub_mul, one_mul, sub_smul, mul_comm s a]
      abel
    simp_rw [hline]
    have hscale : (∫ s in (0 : ℝ)..1, f (a * s)) =
        a⁻¹ • (∫ s in (0 : ℝ)..a, f s) := by
      first
      | simpa only [mul_zero, mul_one] using
          (intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ)) f ha)
      | simpa only [zero_mul, one_mul, mul_comm a] using
          (intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := (1 : ℝ)) f ha)
    rw [hscale, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have hb := (poisson_directionalPrimitive_unitBall_bounds e he F M H α hα hα₁ hM hF).2
  rw [show P = _ from funext hPform]
  first
  | exact hb.continuousOn (ne_of_gt hα)
  | exact hb.continuousOn hα

private theorem poissonPrimitive_hasDerivAt_line {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1)
    (F : EuclideanSpace ℝ (Fin d) → E) (H α : ℝ≥0) (hα : 0 < α)
    (hF : HolderOnWith H α F (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ Metric.ball 0 1) :
    let P (y : EuclideanSpace ℝ (Fin d)) :=
      ∫ s in (0 : ℝ)..⟪y, e⟫_ℝ, F (y - ⟪y, e⟫_ℝ • e + s • e)
    HasDerivAt (fun t : ℝ => P (x + t • e)) (F x) 0 := by
  let D := EuclideanSpace ℝ (Fin d)
  let B : Set D := Metric.ball 0 1
  let P (y : D) := ∫ s in (0 : ℝ)..⟪y, e⟫_ℝ, F (y - ⟪y, e⟫_ℝ • e + s • e)
  change HasDerivAt (fun t : ℝ => P (x + t • e)) (F x) 0
  have hFc : ContinuousOn F B := by
    first
    | exact hF.continuousOn (ne_of_gt hα)
    | exact hF.continuousOn hα
  -- Work on a slightly longer segment of the same line, still inside the ball.
  exact by
    let a : ℝ := ⟪x, e⟫_ℝ
    let p : D := x - a • e
    let v (s : ℝ) := p + s • e
    have hva : v a = x := sub_add_cancel x (a • e)
    have hp : ⟪p, e⟫_ℝ = 0 := by
      simp [p, a, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    have hp' : ⟪e, p⟫_ℝ = 0 := (real_inner_comm p e).trans hp
    have hvnorm (s : ℝ) : ‖v s‖ ^ 2 = ‖p‖ ^ 2 + s ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (v s)]
      simp only [v, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hp, hp', real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_eq_abs, he, mul_one, sq_abs]
      ring
    have hxnorm : ‖x‖ < 1 := by
      simpa only [B, Metric.mem_ball, dist_zero_right] using hx
    have ha₂ : ‖p‖ ^ 2 + a ^ 2 < 1 := by
      rw [← hvnorm, hva]
      nlinarith only [mul_pos (sub_pos.mpr hxnorm)
        (show 0 < 1 + ‖x‖ by positivity)]
    have hr : 0 ≤ 1 - ‖p‖ ^ 2 := by linarith only [ha₂, sq_nonneg a]
    have har : |a| < Real.sqrt (1 - ‖p‖ ^ 2) := by
      apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [sq_abs, Real.sq_sqrt hr]
      linarith only [ha₂]
    obtain ⟨c, hac, hcr⟩ := exists_between har
    have hc : 0 < c := (abs_nonneg a).trans_lt hac
    have hc₂ : c ^ 2 < 1 - ‖p‖ ^ 2 := by
      rw [← Real.sq_sqrt hr]
      exact (sq_lt_sq₀ hc.le (Real.sqrt_nonneg _)).mpr hcr
    have hvB (s : ℝ) (hs : s ∈ Icc (-c) c) : v s ∈ B := by
      have hs₂ : s ^ 2 ≤ c ^ 2 := by
        rw [← sq_abs s]
        exact (sq_le_sq₀ (abs_nonneg _) hc.le).mpr (abs_le.mpr hs)
      change dist (v s) 0 < 1
      rw [dist_zero_right]
      apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [hvnorm, one_pow]
      linarith only [hs₂, hc₂]
    let clamp (s : ℝ) := max (-c) (min c s)
    let g (s : ℝ) := F (v (clamp s))
    have hclamp (s : ℝ) : clamp s ∈ Icc (-c) c :=
      ⟨le_max_left _ _, max_le (by linarith only [hc]) (min_le_left _ _)⟩
    have hclamp_eq {s : ℝ} (hs : s ∈ Icc (-c) c) : clamp s = s := by
      dsimp only [clamp]
      rw [min_eq_right hs.2, max_eq_right hs.1]
    have hvc : Continuous v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hgc : Continuous g :=
      hFc.comp_continuous
        (hvc.comp (continuous_const.max (continuous_const.min continuous_id)))
        (fun s => hvB _ (hclamp s))
    let A (s : ℝ) := ∫ r in (0 : ℝ)..s, g r
    have haI : a ∈ Ioo (-c) c :=
      ⟨(neg_lt_neg hac).trans_le (neg_abs_le a), (le_abs_self a).trans_lt hac⟩
    have hga : g a = F x := by
      change F (v (clamp a)) = F x
      rw [hclamp_eq ⟨haI.1.le, haI.2.le⟩, hva]
    have hAd : HasDerivAt A (F x) a := by
      rw [← hga]
      first
      | exact intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 a)
          hgc.stronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
      | exact intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 a)
          hgc.continuousAt
    have hshift : HasDerivAt (fun t : ℝ => a + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add a
    have hcomp : HasDerivAt (fun t : ℝ => A (a + t)) (F x) 0 := by
      have hd : HasDerivAt A (F x) (a + (0 : ℝ)) := by
        simpa only [add_zero] using hAd
      have hchain : HasDerivAt (A ∘ fun t : ℝ => a + t) ((1 : ℝ) • F x) 0 := by
        exact hd.scomp 0 hshift
      simpa only [Function.comp_def, one_smul] using hchain
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, a + t ∈ Ioo (-c) c := by
      have hmem : ∀ᶠ y : ℝ in 𝓝 (a + (0 : ℝ)), y ∈ Ioo (-c) c :=
        isOpen_Ioo.mem_nhds (by simpa only [add_zero] using haI)
      exact hshift.continuousAt.tendsto.eventually hmem
    have heq : (fun t : ℝ => P (x + t • e)) =ᶠ[𝓝 0] fun t => A (a + t) := by
      filter_upwards [hnear] with t ht
      have hi : ⟪x + t • e, e⟫_ℝ = a + t := by
        simp only [a, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          he, one_pow, mul_one]
      have hproj : x + t • e - (a + t) • e = p := by
        dsimp only [p]
        rw [add_smul]
        abel
      dsimp only [P, A]
      rw [hi, hproj]
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : s ∈ Icc (-c) c := by
        by_cases ht' : 0 ≤ a + t
        · rw [uIcc_of_le ht'] at hs
          exact ⟨(neg_nonpos.mpr hc.le).trans hs.1, hs.2.trans ht.2.le⟩
        · rw [uIcc_comm, uIcc_of_le (le_of_not_ge ht')] at hs
          exact ⟨ht.1.le.trans hs.1, hs.2.trans hc.le⟩
      change F (v s) = F (v (clamp s))
      rw [hclamp_eq hs']
    exact hcomp.congr_of_eventuallyEq heq

/-- The directional primitive has weak derivative `F` in the direction `e` on the unit ball. -/
theorem poisson_directionalPrimitive_unitBall_weak_identity {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1)
    (F : EuclideanSpace ℝ (Fin d) → E) (M H α : ℝ≥0)
    (hα : 0 < α) (hα₁ : α < 1)
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖F x‖ ≤ (M : ℝ))
    (hF : HolderOnWith H α F (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφk : HasCompactSupport φ)
    (hφB : tsupport φ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
    let P (x : EuclideanSpace ℝ (Fin d)) :=
      ∫ s in (0 : ℝ)..⟪x, e⟫_ℝ, F (x - ⟪x, e⟫_ℝ • e + s • e)
    (∫ x in B, (fderiv ℝ φ x e) • P x) = -(∫ x in B, φ x • F x) := by
  let D := EuclideanSpace ℝ (Fin d)
  let B : Set D := Metric.ball 0 1
  let P (x : D) := ∫ s in (0 : ℝ)..⟪x, e⟫_ℝ, F (x - ⟪x, e⟫_ℝ • e + s • e)
  change (∫ x in B, (fderiv ℝ φ x e) • P x) = -(∫ x in B, φ x • F x)
  have hB : IsOpen B := Metric.isOpen_ball
  have hFc : ContinuousOn F B := by
    first
    | exact hF.continuousOn (ne_of_gt hα)
    | exact hF.continuousOn hα
  have hPc : ContinuousOn P B :=
    poissonPrimitive_continuousOn_unitBall e he F M H α hα hα₁ hM hF
  let K := tsupport φ
  let L (x : D) := (fderiv ℝ φ x e) • P x
  let N (x : D) := φ x • F x
  let Q (x : D) := φ x • P x
  let R (x : D) := L x + N x
  have hφdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφdc : Continuous (fun x : D => fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφlocal {x : D} (hx : x ∉ K) : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    by_contra hn
    exact hy (subset_closure hn)
  have hφzero (x : D) (hx : x ∉ K) : φ x = 0 := (hφlocal hx).eq_of_nhds
  have hφdzero (x : D) (hx : x ∉ K) : fderiv ℝ φ x = 0 := by
    have hd : HasFDerivAt φ (0 : D →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (c := (0 : ℝ)) x).congr_of_eventuallyEq (hφlocal hx)
    exact hd.fderiv
  have hLzero (x : D) (hx : x ∉ K) : L x = 0 := by
    simp only [L, hφdzero x hx, ContinuousLinearMap.zero_apply, zero_smul]
  have hNzero (x : D) (hx : x ∉ K) : N x = 0 := by
    simp only [N, hφzero x hx, zero_smul]
  have hQzero (x : D) (hx : x ∉ K) : Q x = 0 := by
    simp only [Q, hφzero x hx, zero_smul]
  obtain ⟨hLc, hLk⟩ := poissonPrimitive_continuous_compactSupport hB hφk
    isClosed_closure hφB (hφdc.continuousOn.smul hPc) hLzero
  obtain ⟨hNc, hNk⟩ := poissonPrimitive_continuous_compactSupport hB hφk
    isClosed_closure hφB (hφ.continuous.continuousOn.smul hFc) hNzero
  obtain ⟨hQc, hQk⟩ := poissonPrimitive_continuous_compactSupport hB hφk
    isClosed_closure hφB (hφ.continuous.continuousOn.smul hPc) hQzero
  have hRzero (x : D) (hx : x ∉ K) : R x = 0 := by
    simp only [R, hLzero x hx, hNzero x hx, add_zero]
  obtain ⟨hRc, hRk⟩ := poissonPrimitive_continuous_compactSupport hB hφk
    isClosed_closure hφB ((hLc.add hNc).continuousOn) hRzero
  have hderiv0 (x : D) : HasDerivAt (fun t : ℝ => Q (x + t • e)) (R x) 0 := by
    have hsmul : HasDerivAt (fun t : ℝ => t • e) e 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const e
    have ht : HasDerivAt (fun t : ℝ => x + t • e) e 0 := hsmul.const_add x
    have hx₀ : x + (0 : ℝ) • e = x := by rw [zero_smul, add_zero]
    by_cases hx : x ∈ B
    · have hφat : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • e) := by
        rw [hx₀]
        exact (hφdiff x).hasFDerivAt
      have hdφ : HasDerivAt (fun t : ℝ => φ (x + t • e)) (fderiv ℝ φ x e) 0 :=
        hφat.comp_hasDerivAt 0 ht
      change HasDerivAt (fun t : ℝ => φ (x + t • e) • P (x + t • e))
        ((fderiv ℝ φ x e) • P x + φ x • F x) 0
      have hPd : HasDerivAt (fun t : ℝ => P (x + t • e)) (F x) 0 :=
        poissonPrimitive_hasDerivAt_line e he F H α hα hF x hx
      have hd := hdφ.smul hPd
      change HasDerivAt (fun t : ℝ => φ (x + t • e) • P (x + t • e)) _ _ at hd
      simpa only [hx₀, add_comm] using hd
    · have hxK : x ∉ K := fun h => hx (hφB h)
      have hnear : ∀ᶠ t : ℝ in 𝓝 0, x + t • e ∈ Kᶜ := by
        have hmem : ∀ᶠ y : D in 𝓝 (x + (0 : ℝ) • e), y ∈ Kᶜ := by
          rw [hx₀]
          exact isClosed_closure.isOpen_compl.mem_nhds hxK
        exact ht.continuousAt.tendsto.eventually hmem
      rw [hRzero x hxK]
      apply (hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq
      filter_upwards [hnear] with t ht'
      exact hQzero _ ht'
  have hderiv (x : D) (t : ℝ) :
      HasDerivAt (fun s : ℝ => Q (x + s • e)) (R (x + t • e)) t := by
    have ht : HasDerivAt (fun s : ℝ => s - t) 1 t :=
      (hasDerivAt_id t).sub_const t
    have hd : HasDerivAt (fun s : ℝ => Q (x + t • e + s • e))
        (R (x + t • e)) (t - t) := by
      simpa only [sub_self] using hderiv0 (x + t • e)
    have heq : (fun s : ℝ => Q (x + t • e + (s - t) • e)) =
        fun s => Q (x + s • e) := by
      funext s
      rw [add_assoc, ← add_smul, add_comm t, sub_add_cancel]
    have hchain : HasDerivAt
        ((fun s : ℝ => Q (x + t • e + s • e)) ∘ fun s : ℝ => s - t)
        ((1 : ℝ) • R (x + t • e)) t := by
      apply HasDerivAt.scomp
      · exact hd
      · exact ht
    change HasDerivAt (fun s : ℝ => Q (x + t • e + (s - t) • e))
      ((1 : ℝ) • R (x + t • e)) t at hchain
    rw [heq, one_smul] at hchain
    exact hchain
  have hzero := poissonPrimitive_integral_line_derivative_eq_zero e Q R hQc hQk hRc hRk hderiv
  have hrestrict (U : D → E) (hU : ∀ x ∉ K, U x = 0) :
      (∫ x in B, U x) = ∫ x, U x := by
    rw [← integral_indicator hB.measurableSet]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ B
    · exact indicator_of_mem hx U
    · rw [indicator_of_notMem hx, hU x (fun hk => hx (hφB hk))]
  change (∫ x in B, L x) = -(∫ x in B, N x)
  rw [hrestrict L hLzero, hrestrict N hNzero]
  have hsum : (∫ x, L x) + (∫ x, N x) = 0 := by
    have hLi : Integrable L (volume : Measure D) := hLc.integrable_of_hasCompactSupport hLk
    have hNi : Integrable N (volume : Measure D) := hNc.integrable_of_hasCompactSupport hNk
    have hadd := integral_add hLi hNi
    change (∫ x, R x) = (∫ x, L x) + (∫ x, N x) at hadd
    exact hadd.symm.trans hzero
  calc
    (∫ x, L x) = ((∫ x, L x) + (∫ x, N x)) - (∫ x, N x) :=
      (add_sub_cancel_right _ _).symm
    _ = -(∫ x, N x) := by rw [hsum, zero_sub]

end Schauder
