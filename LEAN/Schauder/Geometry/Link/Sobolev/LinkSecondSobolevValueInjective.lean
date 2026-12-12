import Schauder.Geometry.Link.Sobolev.LinkFirstSobolevValueInjective
import Schauder.Geometry.Link.Sobolev.LinkSobolevLowerOrderTrans
import Schauder.Geometry.Link.Sobolev.LinkFullCompactSecondDerivativeL2
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartTrace
import Schauder.Geometry.Link.Jets.LinkCompactProjectionDerivativeBounds
import Schauder.Geometry.Link.Charts.LinkChartChristoffelSmooth
import Schauder.Geometry.Link.Jets.LinkFrameJetUpperBound
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open Filter MeasureTheory TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

noncomputable section

private theorem second_memLp_of_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E}
    (hm : AEStronglyMeasurable f μ) {r : ℝ≥0∞}
    (hb : eLpNorm f 2 μ ≤ r) (hr : r ≠ ⊤) : MemLp f 2 μ := by
  have hf := hb.trans_lt (lt_top_iff_ne_top.mpr hr)
  first | exact ⟨hm, hf⟩ | exact hf

private theorem second_norm_toLp_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E}
    (hf : MemLp f 2 μ) (C : ℝ≥0) {r : ℝ} (hr : 0 ≤ r)
    (hb : eLpNorm f 2 μ ≤ (C : ℝ≥0∞) * ENNReal.ofReal r) :
    ‖hf.toLp f‖ ≤ (C : ℝ) * r := by
  rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  have htop : (C : ℝ≥0∞) * ENNReal.ofReal r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hr]
    using ENNReal.toReal_mono htop hb

private theorem second_eLpNorm_mono {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure α}
    {f : α → E} {g : α → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ p ∂μ, ‖f p‖ ≤ ‖g p‖) :
    eLpNorm f 2 μ ≤ eLpNorm g 2 μ := by
  have hₑ : ∀ᵐ p ∂μ, ‖f p‖ₑ ≤ ‖g p‖ₑ := by
    filter_upwards [h] with p hp
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hp
  apply eLpNorm_mono_ae <;> first | exact h | exact hₑ | exact hf | exact hg

private theorem second_lp_norm_mono {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure α}
    (f : Lp E 2 μ) (g : Lp F 2 μ) (h : ∀ᵐ p ∂μ, ‖f p‖ ≤ ‖g p‖) :
    ‖f‖ ≤ ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp g).ne
    (second_eLpNorm_mono (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g) h)

private theorem second_ofReal_norm_lp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (f : Lp E 2 μ) :
    ENNReal.ofReal ‖f‖ = eLpNorm (f : α → E) 2 μ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp f).ne]

private def second_normLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (f : Lp E 2 μ) : Lp ℝ 2 μ :=
  let h : MemLp (fun p => ‖f p‖) 2 μ :=
    second_memLp_of_bound (Lp.aestronglyMeasurable f).norm
      (second_eLpNorm_mono (Lp.aestronglyMeasurable f).norm
        (Lp.aestronglyMeasurable f) (Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (norm_nonneg (f p))]))
      (Lp.memLp f).ne
  h.toLp _

private theorem second_normLp_ae {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (f : Lp E 2 μ) :
    (second_normLp f : α → ℝ) =ᵐ[μ] fun p => ‖f p‖ := by
  unfold second_normLp
  exact MemLp.coeFn_toLp _

private theorem second_normLp_norm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (f : Lp E 2 μ) :
    ‖second_normLp f‖ ≤ ‖f‖ := by
  apply second_lp_norm_mono (second_normLp f) f
  filter_upwards [second_normLp_ae f] with p hp
  rw [hp, Real.norm_of_nonneg (norm_nonneg (f p))]

private theorem second_lp_norm_le_add {α E F H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup H]
    {μ : Measure α} (f : Lp E 2 μ) (g : Lp F 2 μ) (h : Lp H 2 μ)
    (C : ℝ≥0) (hb : ∀ᵐ p ∂μ, ‖f p‖ ≤ (C : ℝ) * (‖g p‖ + ‖h p‖)) :
    ‖f‖ ≤ (C : ℝ) * (‖g‖ + ‖h‖) := by
  let s := second_normLp g + second_normLp h
  let q := (C : ℝ) • s
  have hq : ∀ᵐ p ∂μ, ‖f p‖ ≤ ‖q p‖ := by
    filter_upwards [hb, Lp.coeFn_smul (C : ℝ) s,
      Lp.coeFn_add (second_normLp g) (second_normLp h),
      second_normLp_ae g, second_normLp_ae h] with p hp hsmul hadd hg hh
    change q p = (C : ℝ) * s p at hsmul
    change s p = second_normLp g p + second_normLp h p at hadd
    rw [hsmul, hadd, hg, hh, Real.norm_of_nonneg
      (mul_nonneg C.coe_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
    exact hp
  calc
    ‖f‖ ≤ ‖q‖ := second_lp_norm_mono f q hq
    _ = (C : ℝ) * ‖s‖ := by rw [show q = (C : ℝ) • s from rfl, norm_smul,
      Real.norm_of_nonneg C.coe_nonneg]
    _ ≤ (C : ℝ) * (‖g‖ + ‖h‖) :=
      mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add (second_normLp_norm g)
          (second_normLp_norm h))) C.coe_nonneg

private def second_postcompLp {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} (T : E →L[ℝ] F) (f : Lp E 2 μ) : Lp F 2 μ :=
  let h : MemLp (fun p => T (f p)) 2 μ := by
    have hf : MemLp (f : α → E) 2 μ := by
      first | exact ⟨Lp.aestronglyMeasurable f, Lp.memLp f⟩ | exact Lp.memLp f
    first
    | exact T.comp_memLp hf
    | exact hf.continuousLinearMap_comp T
  h.toLp _

private theorem second_postcompLp_ae {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} (T : E →L[ℝ] F) (f : Lp E 2 μ) :
    (second_postcompLp T f : α → F) =ᵐ[μ] fun p => T (f p) := by
  unfold second_postcompLp
  exact MemLp.coeFn_toLp _

private def second_postcompLpCLM {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} (T : E →L[ℝ] F) : Lp E 2 μ →L[ℝ] Lp F 2 μ := by
  let L : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ :=
    { toFun := second_postcompLp T
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [second_postcompLp_ae T (f + g), second_postcompLp_ae T f,
          second_postcompLp_ae T g, Lp.coeFn_add f g,
          Lp.coeFn_add (second_postcompLp T f) (second_postcompLp T g)]
          with p hfg hf hg hadd hsum
        simp only [Pi.add_apply] at hadd hsum
        rw [hfg, hadd, hsum, hf, hg, map_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [second_postcompLp_ae T (c • f), second_postcompLp_ae T f,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (second_postcompLp T f)]
          with p hcf hf hsmul hresult
        simp only [Pi.smul_apply] at hsmul hresult
        change second_postcompLp T (c • f) p = (c • second_postcompLp T f) p
        rw [hcf, hsmul, hresult, hf, map_smul] }
  refine L.mkContinuous ‖T‖ fun f => ?_
  change ‖second_postcompLp T f‖ ≤ ‖T‖ * ‖f‖
  have hle : ‖second_postcompLp T f‖ ≤ ‖(‖T‖ : ℝ) • f‖ := by
    apply second_lp_norm_mono (second_postcompLp T f) (‖T‖ • f)
    filter_upwards [second_postcompLp_ae T f, Lp.coeFn_smul (‖T‖ : ℝ) f]
      with p hp hs
    simp only [Pi.smul_apply] at hs
    rw [hp, hs, norm_smul, Real.norm_of_nonneg (norm_nonneg T)]
    exact T.le_opNorm _
  simpa only [norm_smul, Real.norm_of_nonneg (norm_nonneg T)] using hle

private theorem second_postcompLpCLM_ae {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} (T : E →L[ℝ] F) (f : Lp E 2 μ) :
    (second_postcompLpCLM T f : α → F) =ᵐ[μ] fun p => T (f p) :=
  second_postcompLp_ae T f

local instance secondHessianNormedAddCommGroup {l d : ℕ} :
    NormedAddCommGroup (Vec l →L[ℝ] Vec l →L[ℝ] Vec d) :=
  inferInstance

local instance secondHessianNormedSpace {l d : ℕ} :
    NormedSpace ℝ (Vec l →L[ℝ] Vec l →L[ℝ] Vec d) :=
  inferInstance

set_option maxHeartbeats 1600000 in
private theorem second_hessian_limit_zero {l d : ℕ} (U : Opens (Vec l))
    (f : ℕ → Vec l → Vec d) (hf : ∀ n, ContDiffOn ℝ 2 (f n) U)
    (D : ℕ → Lp (Vec l →L[ℝ] Vec d) 2 ((volume : Measure (Vec l)).restrict U))
    (H : ℕ → Lp (Vec l →L[ℝ] Vec l →L[ℝ] Vec d) 2
      ((volume : Measure (Vec l)).restrict U))
    (hD : ∀ n, (D n : Vec l → (Vec l →L[ℝ] Vec d))
      =ᵐ[(volume : Measure (Vec l)).restrict U] fderiv ℝ (f n))
    (hH : ∀ n, (H n : Vec l → (Vec l →L[ℝ] Vec l →L[ℝ] Vec d))
      =ᵐ[(volume : Measure (Vec l)).restrict U] fderiv ℝ (fderiv ℝ (f n)))
    (hDlim : Tendsto D atTop (𝓝 0))
    (G : Lp (Vec l →L[ℝ] Vec l →L[ℝ] Vec d) 2
      ((volume : Measure (Vec l)).restrict U))
    (hHlim : Tendsto H atTop (𝓝 G)) : G = 0 := by
  let μ := (volume : Measure (Vec l)).restrict U
  let e (a : Fin l) : Vec l := EuclideanSpace.single a 1
  let E (a : Fin l) := ContinuousLinearMap.apply ℝ (Vec d) (e a)
  let P (a : Fin l) :
      (Vec l →L[ℝ] Vec l →L[ℝ] Vec d) →L[ℝ] (Vec l →L[ℝ] Vec d) :=
    (ContinuousLinearMap.compL ℝ (Vec l) (Vec l →L[ℝ] Vec d) (Vec d)) (E a)
  have hslot (a : Fin l) : second_postcompLpCLM (P a) G = 0 := by
    let g (n : ℕ) (p : Vec l) : Vec d := fderiv ℝ (f n) p (e a)
    have hDf (n : ℕ) (p : Vec l) (hp : p ∈ U) :
        ContDiffAt ℝ 1 (fderiv ℝ (f n)) p :=
      ((hf n).contDiffAt (U.isOpen.mem_nhds hp)).fderiv_right (by decide)
    have hg (n : ℕ) : ContDiffOn ℝ 1 (g n) U := fun p hp =>
      ((hDf n p hp).clm_apply contDiffAt_const).contDiffWithinAt
    have hgd (n : ℕ) (p : Vec l) (hp : p ∈ U) :
        fderiv ℝ (g n) p = P a (fderiv ℝ (fderiv ℝ (f n)) p) := by
      have hd := ((hDf n p hp).differentiableAt one_ne_zero).hasFDerivAt
      exact ((E a).hasFDerivAt.comp p hd).fderiv
    let D' (n : ℕ) := second_postcompLpCLM (E a) (D n)
    let H' (n : ℕ) := second_postcompLpCLM (P a) (H n)
    have hga (n : ℕ) : (D' n : Vec l → Vec d) =ᵐ[μ] g n := by
      filter_upwards [second_postcompLpCLM_ae (E a) (D n), hD n] with p hp hd
      exact hp.trans (congrArg (E a) hd)
    have hgda (n : ℕ) : (H' n : Vec l → (Vec l →L[ℝ] Vec d))
        =ᵐ[μ] fderiv ℝ (g n) := by
      filter_upwards [second_postcompLpCLM_ae (P a) (H n), hH n,
        ae_restrict_mem (μ := (volume : Measure (Vec l))) U.isOpen.measurableSet]
        with p hp hh hpu
      exact hp.trans ((congrArg (P a) hh).trans (hgd n p hpu).symm)
    have hm (n : ℕ) : MemLp (g n) 2 μ := by
      apply second_memLp_of_bound ((Lp.aestronglyMeasurable (D' n)).congr (hga n))
        (le_of_eq (eLpNorm_congr_ae (hga n)).symm)
      exact (Lp.memLp (D' n)).ne
    have hmd (n : ℕ) : MemLp (fderiv ℝ (g n)) 2 μ := by
      apply second_memLp_of_bound ((Lp.aestronglyMeasurable (H' n)).congr (hgda n))
        (le_of_eq (eLpNorm_congr_ae (hgda n)).symm)
      exact (Lp.memLp (H' n)).ne
    have hmEq : (fun n => (hm n).toLp (g n)) = D' :=
      funext fun n => Lp.ext ((hm n).coeFn_toLp.trans (hga n).symm)
    have hmdEq : (fun n => (hmd n).toLp (fderiv ℝ (g n))) = H' :=
      funext fun n => Lp.ext ((hmd n).coeFn_toLp.trans (hgda n).symm)
    apply eq_zero_of_local_L2_fderiv_limit U g hg hm hmd
    · rw [hmEq]
      have h : Tendsto D' atTop
          (𝓝 (second_postcompLpCLM (μ := μ) (E a) 0)) :=
        ((second_postcompLpCLM (μ := μ) (E a)).continuous.tendsto 0).comp hDlim
      rw [map_zero] at h
      exact h
    · rw [hmdEq]
      have h : Tendsto H' atTop
          (𝓝 (second_postcompLpCLM (μ := μ) (P a) G)) :=
        ((second_postcompLpCLM (μ := μ) (P a)).continuous.tendsto G).comp hHlim
      exact h
  have hslots (a : Fin l) : ∀ᵐ p ∂μ, P a (G p) = 0 := by
    have h := second_postcompLpCLM_ae (P a) G
    rw [hslot a] at h
    filter_upwards [h, Lp.coeFn_zero (Vec l →L[ℝ] Vec d) (2 : ℝ≥0∞) μ]
      with p hp hz
    exact hp.symm.trans hz
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hslots,
    Lp.coeFn_zero (Vec l →L[ℝ] Vec l →L[ℝ] Vec d) (2 : ℝ≥0∞) μ]
    with p hp hz
  rw [hz]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change G p v w = 0
  let b := EuclideanSpace.basisFun (Fin l) ℝ
  have hw (a : Fin l) : G p v (b a) = 0 := by
    have ha := congrArg (fun L : Vec l →L[ℝ] Vec d => L v) (hp a)
    simpa only [P, E, e, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.zero_apply, EuclideanSpace.basisFun_apply, b] using ha
  calc
    G p v w = G p v (∑ a, b.repr w a • b a) :=
      congrArg (G p v) (b.sum_repr w).symm
    _ = 0 := by simp only [map_sum, map_smul, hw, smul_zero, Finset.sum_const_zero]

private theorem second_rep_sub {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u v : SmoothNormalSection A) (x y : LinkJetL2 A 2)
    (hu : ∀ t : LinkJetIndex A 2, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (x t) p = weightedJetComponent A u t p)
    (hv : ∀ t : LinkJetIndex A 2, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (y t) p = weightedJetComponent A v t p) :
    ∃ w : SmoothNormalSection A,
      (∀ θ : Γ, (w.val θ).val = (u.val θ).val - (v.val θ).val) ∧
      (∀ t : LinkJetIndex A 2, ∀ᵐ p ∂(volume : Measure (Vec l)),
        ((x - y) t) p = weightedJetComponent A w t p) := by
  let w : SmoothNormalSection A := ⟨fun θ => u.val θ - v.val θ,
    fun i m => (u.property i m).sub (v.property i m)⟩
  refine ⟨w, fun _ => rfl, ?_⟩
  intro t
  rw [PiLp.sub_apply]
  filter_upwards [Lp.coeFn_sub (x t) (y t), hu t, hv t] with p hsub hx hy
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hx, hy]
  have hw (θ : Γ) : w.val θ = (1 : ℝ) • u.val θ + (-1 : ℝ) • v.val θ := by
    simp only [w, one_smul, neg_smul, sub_eq_add_neg]
  simpa only [one_smul, neg_smul, sub_eq_add_neg] using
    (weightedJetComponent_linear_combination A hsphere u v w 1 (-1) hw t p).symm

private theorem second_frame_sum_bound {l d : ℕ} {ι σ : Type*} [Fintype ι]
    (K : Set (Vec l)) (hK : IsCompact K) (c : Vec l → ι → ℝ)
    (q : σ → Vec l → ι → Vec d) (r : σ → Vec l → ℝ)
    (hc : ∀ b, ContinuousOn (fun p => c p b) K)
    (hr₀ : ∀ u p, 0 ≤ r u p)
    (hr : ∀ u p, p ∈ K → ∀ b, ‖q u p b‖ ≤ r u p) :
    ∃ B : ℝ≥0, ∀ u p, p ∈ K →
      ‖∑ b, c p b • q u p b‖ ≤ (B : ℝ) * r u p := by
  classical
  let W (p : Vec l) := ∑ b, ‖c p b‖
  have hsum (s : Finset ι) : ContinuousOn (fun p => ∑ b ∈ s, ‖c p b‖) K := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (continuousOn_const : ContinuousOn (fun _ : Vec l => (0 : ℝ)) K)
    | insert b s hb ih =>
      have hadd := (hc b).norm.add ih
      change ContinuousOn (fun p => ‖c p b‖ + ∑ j ∈ s, ‖c p j‖) K at hadd
      simpa only [Finset.sum_insert hb] using hadd
  have hW : ContinuousOn W K := hsum Finset.univ
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hW).bddAbove
  refine ⟨⟨max 0 M, le_max_left _ _⟩, fun u p hp => ?_⟩
  calc
    _ ≤ ∑ b, ‖c p b • q u p b‖ := norm_sum_le _ _
    _ ≤ ∑ b, ‖c p b‖ * r u p := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hr u p hp b) (norm_nonneg _)
    _ = W p * r u p := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((hM (Set.mem_image_of_mem W hp)).trans (le_max_right _ _)) (hr₀ u p)

private theorem second_weight_bound {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) {K : Set (Vec l)}
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ b : ℝ≥0, ∀ p ∈ K,
      |Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)| ≤ (b : ℝ) := by
  let x := A.param i
  have hvec (a : Fin l) : ContinuousOn (linkChartVector x a) K := by
    intro p hp
    have hD : ContDiffAt ℝ 0 (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
      ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds (hKi hp))).fderiv_right
        (by norm_num)
    exact (hD.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  have hg : ContinuousOn (linkChartMetric x) K :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => (hvec a).inner (hvec b)
  have hd : Continuous (fun M : Matrix (Fin l) (Fin l) ℝ => M.det) := by
    classical
    simp only [Matrix.det_apply]
    fun_prop
  have hw := ((Real.continuous_sqrt.comp_continuousOn
    (Real.continuous_sqrt.comp_continuousOn (hd.comp_continuousOn hg)))).abs
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hw).bddAbove
  exact ⟨⟨max 0 M, le_max_left _ _⟩, fun p hp =>
    (hM (Set.mem_image_of_mem _ hp)).trans (le_max_right _ _)⟩

section CompactChartJetUpperBound

local instance secondChartJetNormedAddCommGroup {l d : ℕ} :
    NormedAddCommGroup (Vec l →L[ℝ] Vec d →L[ℝ] Vec d) :=
  inferInstance

local instance secondChartJetNormedSpace {l d : ℕ} :
    NormedSpace ℝ (Vec l →L[ℝ] Vec d →L[ℝ] Vec d) :=
  inferInstance

-- Keep the compact-chart estimate local: importing its standalone module
-- together with the second-derivative recovery module collides on instance names.
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem LinkAtlas.exists_norm_linkChartJet_two_le_ambient_on_compact
    {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (K : Set (Vec l)) (hK : IsCompact K)
    (hKs : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (p : Vec l),
      p ∈ K → ∀ a : Fin 2 → Fin l,
        let U : Vec l → Vec d := fun q => (u.val ((A.param i) q)).val
        ‖linkChartJet (A.param i) u.val 2 p a‖ ≤
          C * (‖fderiv ℝ (fderiv ℝ U) p‖ + ‖fderiv ℝ U p‖) := by
  classical
  let x := A.param i
  let P (q : Vec l) : Vec d →L[ℝ] Vec d :=
    (sphericalNormalFiber Γ (x q)).starProjection
  let e (j : Fin l) : Vec l := EuclideanSpace.single j 1
  have he (j : Fin l) : ‖e j‖ = 1 := by
    simpa only [e, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin l) ℝ).orthonormal.norm_eq_one j
  have hP : ContDiffOn ℝ 2 P x.source := fun q hq =>
    (A.contDiffAt_sphericalNormalProjection hsphere hq 2).contDiffWithinAt
  obtain ⟨B, hB, hPB⟩ :=
    exists_bound_projection_fderiv_fderiv_on_compact x.open_source hK hKs P hP
  have hcontract (q : Vec l) (v : Vec d) : ‖P q v‖ ≤ ‖v‖ := by
    let S := sphericalNormalFiber Γ (x q)
    change ‖S.starProjection v‖ ≤ ‖v‖
    first
    | exact S.norm_starProjection_apply_le v
    | exact S.norm_starProjection_le v
    | rw [← Submodule.coe_orthogonalProjectionOnto_apply]
      change ‖S.orthogonalProjectionOnto v‖ ≤ ‖v‖
      first
      | exact S.norm_orthogonalProjectionOnto_apply_le v
      | exact S.norm_orthogonalProjectionOnto_le v
      | calc
          _ ≤ ‖S.orthogonalProjectionOnto‖ * ‖v‖ :=
            S.orthogonalProjectionOnto.le_opNorm v
          _ ≤ 1 * ‖v‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
            first
            | exact S.norm_orthogonalProjectionOnto_le
            | exact S.norm_orthogonalProjectionOnto_le_one
          _ = _ := one_mul _

  have hcoeff (j : Fin l × Fin l × Fin l) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ q ∈ K,
        ‖linkChristoffel x q j.1 j.2.1 j.2.2‖ ≤ c := by
    let g (q : Vec l) : ℝ := ‖linkChristoffel x q j.1 j.2.1 j.2.2‖
    have hg : ContinuousOn g K :=
      ((A.contDiffOn_linkChristoffel i j.1 j.2.1 j.2.2 0).continuousOn.norm).mono hKs
    obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hg).bddAbove
    refine ⟨max b 0, le_max_right _ _, ?_⟩
    intro q hq
    exact (hb (show g q ∈ g '' K from ⟨q, hq, rfl⟩)).trans (le_max_left _ _)
  choose c hc hcb using hcoeff
  let G : ℝ := ∑ j : Fin l × Fin l × Fin l, c j
  have hG : 0 ≤ G := Finset.sum_nonneg fun j _ => hc j
  have hΓ (q : Vec l) (hq : q ∈ K) (r s t : Fin l) :
      ‖linkChristoffel x q r s t‖ ≤ G :=
    (hcb (r, s, t) q hq).trans
      (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ (r, s, t)))
  let M : ℝ := B + (l : ℝ) * G
  have hM : 0 ≤ M := add_nonneg hB (mul_nonneg (Nat.cast_nonneg _) hG)
  refine ⟨1 + M, add_nonneg zero_le_one hM, ?_⟩

  intro u p hp a
  let U (q : Vec l) : Vec d := (u.val (x q)).val
  let V (j : Fin l) (q : Vec l) : Vec d := fderiv ℝ U q (e j)
  let D : ℝ := ‖fderiv ℝ U p‖
  let H : ℝ := ‖fderiv ℝ (fderiv ℝ U) p‖
  change ‖linkChartJet x u.val 2 p a‖ ≤ (1 + M) * (H + D)
  have hpSource := x.open_source.mem_nhds (hKs hp)
  have hU : ContDiffOn ℝ 2 U x.source := u.property i 2
  have hDU : ContDiffAt ℝ 1 (fderiv ℝ U) p :=
    (hU.contDiffAt hpSource).fderiv_right (by decide)
  have hDUd := hDU.differentiableAt (by norm_num)
  have hPd := (hP.contDiffAt hpSource).differentiableAt (by norm_num)
  have hDP : ‖fderiv ℝ P p‖ ≤ B :=
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ P) p))).trans (hPB p hp)
  have hV (s : Fin l) :
      HasFDerivAt (V s) ((ContinuousLinearMap.apply ℝ (Vec d) (e s)).comp
        (fderiv ℝ (fderiv ℝ U) p)) p := by
    let L := ContinuousLinearMap.apply ℝ (Vec d) (e s)
    have hL : HasFDerivAt L L (fderiv ℝ U p) := L.hasFDerivAt
    exact hL.comp p hDUd.hasFDerivAt
  have hproduct (r s : Fin l) :
      chartPartial r (fun q => P q (V s q)) p =
        fderiv ℝ P p (e r) (V s p) +
          P p (fderiv ℝ (fderiv ℝ U) p (e r) (e s)) := by
    have h := congrArg (fun L : Vec l →L[ℝ] Vec d => L (e r))
      (hPd.hasFDerivAt.clm_apply (hV s)).fderiv
    first
    | exact h
    | exact h.trans (add_comm _ _)
  have hjet :
      linkChartJet x u.val 2 p a =
        P p (chartPartial (a 0) (fun q => P q (V (a 1) q)) p) -
          ∑ j : Fin l, linkChristoffel x p (a 0) (a 1) j •
            linkChartJet x u.val 1 p (fun _ => j) := by
    rw [linkChartJet_two_eq]
    simp only [linkChartJet_one_eq] <;> rfl

  have hpartial (j : Fin l) : ‖V j p‖ ≤ D := by
    calc
      _ ≤ D * ‖e j‖ := (fderiv ℝ U p).le_opNorm _
      _ = D := by rw [he, mul_one]
  have hsecond (r s : Fin l) : ‖fderiv ℝ (fderiv ℝ U) p (e r) (e s)‖ ≤ H := by
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ U) p (e r)‖ * ‖e s‖ :=
        (fderiv ℝ (fderiv ℝ U) p (e r)).le_opNorm _
      _ = ‖fderiv ℝ (fderiv ℝ U) p (e r)‖ := by rw [he, mul_one]
      _ ≤ H * ‖e r‖ := (fderiv ℝ (fderiv ℝ U) p).le_opNorm _
      _ = H := by rw [he, mul_one]
  have hprojectionTerm (r s : Fin l) : ‖fderiv ℝ P p (e r) (V s p)‖ ≤ B * D := by
    have hr : ‖fderiv ℝ P p (e r)‖ ≤ B := by
      calc
        _ ≤ ‖fderiv ℝ P p‖ * ‖e r‖ := (fderiv ℝ P p).le_opNorm _
        _ = ‖fderiv ℝ P p‖ := by rw [he, mul_one]
        _ ≤ B := hDP
    exact ((fderiv ℝ P p (e r)).le_opNorm (V s p)).trans
      (mul_le_mul hr (hpartial s) (norm_nonneg _) hB)
  have hprojected (r s : Fin l) :
      ‖P p (chartPartial r (fun q => P q (V s q)) p)‖ ≤ B * D + H := by
    refine (hcontract p _).trans ?_
    rw [hproduct r s]
    exact (norm_add_le _ _).trans
      (add_le_add (hprojectionTerm r s) ((hcontract p _).trans (hsecond r s)))
  have hfirst (j : Fin l) : ‖linkChartJet x u.val 1 p (fun _ => j)‖ ≤ D := by
    rw [linkChartJet_one_eq]
    exact (hcontract p (V j p)).trans (hpartial j)
  have hcorrection :
      ‖∑ j : Fin l, linkChristoffel x p (a 0) (a 1) j •
        linkChartJet x u.val 1 p (fun _ => j)‖ ≤ (l : ℝ) * G * D := by
    calc
      _ ≤ ∑ j : Fin l, ‖linkChristoffel x p (a 0) (a 1) j •
          linkChartJet x u.val 1 p (fun _ => j)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin l, G * D := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul]
        exact mul_le_mul (hΓ p hp (a 0) (a 1) j) (hfirst j) (norm_nonneg _) hG
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]
  rw [hjet]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (B * D + H) + (l : ℝ) * G * D :=
      add_le_add (hprojected (a 0) (a 1)) hcorrection
    _ = H + M * D := by dsimp only [M]; ring
    _ ≤ (H + M * D) + (D + M * H) := by
      have hD_nonneg : 0 ≤ D := norm_nonneg (fderiv ℝ U p)
      have hH_nonneg : 0 ≤ H := norm_nonneg (fderiv ℝ (fderiv ℝ U) p)
      exact le_add_of_nonneg_right (add_nonneg hD_nonneg (mul_nonneg hM hH_nonneg))
    _ = (1 + M) * (H + D) := by ring

end CompactChartJetUpperBound

private theorem second_continuousOn_finset_sum {α ι : Type*} [TopologicalSpace α]
    {K : Set α} (s : Finset ι) (g : α → ι → ℝ)
    (hg : ∀ j, ContinuousOn (fun p => g p j) K) :
    ContinuousOn (fun p => ∑ j ∈ s, g p j) K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (continuousOn_const : ContinuousOn (fun _ : α => (0 : ℝ)) K)
  | insert j s hj ih =>
    have hadd := (hg j).add ih
    change ContinuousOn (fun p => g p j + ∑ b ∈ s, g p b) K at hadd
    simpa only [Finset.sum_insert hj] using hadd

private theorem second_continuousAt_finset_sum {X ι : Type*} [TopologicalSpace X]
    {p : X} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ b, ContinuousAt (f b) p) :
    ContinuousAt (fun q => ∑ b ∈ s, f b q) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b).add ih

private theorem second_continuousAt_finset_prod {X ι : Type*} [TopologicalSpace X]
    {p : X} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ b, ContinuousAt (f b) p) :
    ContinuousAt (fun q => ∏ b ∈ s, f b q) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuousAt_const
  | insert b s hb ih =>
    simp only [Finset.prod_insert hb]
    exact (hf b).mul ih

private theorem second_continuousAt_det {X : Type*} [TopologicalSpace X]
    {l : ℕ} {p : X} (M : X → Matrix (Fin l) (Fin l) ℝ)
    (hM : ∀ a b, ContinuousAt (fun q => M q a b) p) :
    ContinuousAt (fun q => (M q).det) p := by
  classical
  let summand (σ : Equiv.Perm (Fin l)) (q : X) : ℝ :=
    Equiv.Perm.sign σ • ∏ b : Fin l, M q (σ b) b
  have hsummand (σ : Equiv.Perm (Fin l)) : ContinuousAt (summand σ) p := by
    have hprod : ContinuousAt (fun q => ∏ b : Fin l, M q (σ b) b) p :=
      second_continuousAt_finset_prod Finset.univ (fun b q => M q (σ b) b)
        (fun b => hM (σ b) b)
    have hsign : ContinuousAt (fun _ : X => ((Equiv.Perm.sign σ : ℤ) : ℝ)) p :=
      continuousAt_const
    apply (hsign.mul hprod).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun q => by
      simp only [summand, Units.smul_def, zsmul_eq_mul, Pi.mul_apply]
  simp only [Matrix.det_apply]
  change ContinuousAt (fun q => ∑ σ : Equiv.Perm (Fin l), summand σ q) p
  exact second_continuousAt_finset_sum Finset.univ summand hsummand

set_option maxHeartbeats 1600000 in
private theorem second_frame_coefficient_sq_bound {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (K : Set (Vec l)) (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ M : ℝ≥0, ∀ p ∈ K,
      (∑ b : Fin 2 → Fin d, ∑ I : Fin 2 → Fin l,
        (∏ j : Fin 2, projectedChartCoeff (A.param i) p (I j) (b j)) ^ 2) ≤
          (M : ℝ) := by
  classical
  let x := A.param i
  let c (p : Vec l) (b : Fin 2 → Fin d) (I : Fin 2 → Fin l) : ℝ :=
    ∏ j : Fin 2, projectedChartCoeff x p (I j) (b j)
  let W (p : Vec l) : ℝ := ∑ b : Fin 2 → Fin d, ∑ I : Fin 2 → Fin l, c p b I ^ 2
  have hcoeff (r : Fin l) (s : Fin d) :
      ContinuousOn (fun p => projectedChartCoeff x p r s) x.source := by
    intro p hp
    let g (q : Vec l) := linkChartMetric x q
    have hD : ContDiffAt ℝ 0 (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
      ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).fderiv_right
        (by norm_num)
    have hvec (a : Fin l) : ContinuousAt (linkChartVector x a) p := by
      change ContinuousAt (fun q =>
        fderiv ℝ (fun t : Vec l => (x t).val) q (EuclideanSpace.single a 1)) p
      exact (hD.clm_apply contDiffAt_const).continuousAt
    have hmetric (a b : Fin l) : ContinuousAt (fun q => g q a b) p :=
      (hvec a).inner (hvec b)
    have hreg : (g p).det ≠ 0 :=
      ne_of_gt (A.posDef_chartMetric (i := i) hp).det_pos
    have hrecip : ContinuousAt (fun q => (g q).det⁻¹) p :=
      (second_continuousAt_det g hmetric).inv₀ hreg
    have hadj (a b : Fin l) : ContinuousAt (fun q => (g q).adjugate a b) p := by
      let row : Fin l → ℝ := Pi.single a 1
      have hentry (j k : Fin l) :
          ContinuousAt (fun q => ((g q).updateRow b row) j k) p := by
        by_cases hj : j = b
        · have hconst : ContinuousAt (fun _ : Vec l => row k) p := continuousAt_const
          simpa [Matrix.updateRow, Function.update, hj] using hconst
        · simpa [Matrix.updateRow, Function.update, hj, Ne.symm hj] using hmetric j k
      simp only [Matrix.adjugate_apply]
      exact second_continuousAt_det (fun q => (g q).updateRow b row) hentry
    have hinv (a b : Fin l) : ContinuousAt (fun q => (g q)⁻¹ a b) p := by
      have hentry (q : Vec l) :
          (g q)⁻¹ a b = (g q).det⁻¹ * (g q).adjugate a b := by
        -- Expose the scalar entry without introducing a unit witness for the determinant.
        change Ring.inverse (g q).det * (g q).adjugate a b =
          (g q).det⁻¹ * (g q).adjugate a b
        rw [Ring.inverse_eq_inv']
      have hmul : ContinuousAt (fun q => (g q).det⁻¹ * (g q).adjugate a b) p :=
        hrecip.mul (hadj a b)
      rw [show (fun q => (g q)⁻¹ a b) =
        (fun q => (g q).det⁻¹ * (g q).adjugate a b) from funext hentry]
      exact hmul
    let E : Vec d := EuclideanSpace.single s 1
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun q => ∑ j : Fin l,
      (g q)⁻¹ r j * ⟪linkChartVector x j q, E⟫_ℝ) p
    exact second_continuousAt_finset_sum Finset.univ
      (fun j q => (g q)⁻¹ r j * ⟪linkChartVector x j q, E⟫_ℝ)
      (fun j => (hinv r j).mul ((hvec j).inner continuousAt_const))
  have hc (b : Fin 2 → Fin d) (I : Fin 2 → Fin l) :
      ContinuousOn (fun p => c p b I) K := by
    have hmul := ((hcoeff (I 0) (b 0)).mono hKi).mul
      ((hcoeff (I 1) (b 1)).mono hKi)
    change ContinuousOn (fun p => ∏ j : Fin 2, projectedChartCoeff x p (I j) (b j)) K
    rw [show (fun p : Vec l => ∏ j : Fin 2, projectedChartCoeff x p (I j) (b j)) =
      (fun p => projectedChartCoeff x p (I 0) (b 0) *
        projectedChartCoeff x p (I 1) (b 1)) from
      funext fun p => Fin.prod_univ_two (fun j => projectedChartCoeff x p (I j) (b j))]
    exact hmul
  have hinner (b : Fin 2 → Fin d) :
      ContinuousOn (fun p => ∑ I : Fin 2 → Fin l, c p b I ^ 2) K :=
    second_continuousOn_finset_sum Finset.univ (fun p I => c p b I ^ 2)
      (fun I => (hc b I).pow 2)
  have hW : ContinuousOn W K :=
    second_continuousOn_finset_sum Finset.univ
      (fun p b => ∑ I : Fin 2 → Fin l, c p b I ^ 2) hinner
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hW).bddAbove
  refine ⟨⟨max 0 M, le_max_left _ _⟩, fun p hp => ?_⟩
  change W p ≤ max 0 M
  exact (hM (Set.mem_image_of_mem W hp)).trans (le_max_right _ _)

private theorem second_component_bound_of_sum_sq {ι κ : Type*}
    [Fintype ι] [Fintype κ] (a : ι) (F : ι → ℝ) (Q : κ → ℝ)
    (M C : ℝ≥0) {W r : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ F a)
    (hW : W ≤ (M : ℝ))
    (hcompare : (∑ b, F b ^ 2) ≤ W * (∑ I, Q I ^ 2))
    (hQ : ∀ I, 0 ≤ Q I ∧ Q I ≤ (C : ℝ) * r) :
    F a ≤ (Real.sqrt ((M : ℝ) * (Fintype.card κ : ℝ)) * (C : ℝ)) * r := by
  classical
  have hMr : 0 ≤ (M : ℝ) * (Fintype.card κ : ℝ) :=
    mul_nonneg M.coe_nonneg (Nat.cast_nonneg _)
  have hCr : 0 ≤ (C : ℝ) * r := mul_nonneg C.coe_nonneg hr
  have hQsum : (∑ I, Q I ^ 2) ≤ (Fintype.card κ : ℝ) * ((C : ℝ) * r) ^ 2 := by
    calc
      (∑ I, Q I ^ 2) ≤ ∑ _ : κ, ((C : ℝ) * r) ^ 2 :=
        Finset.sum_le_sum fun I _ => (sq_le_sq₀ (hQ I).1 hCr).2 (hQ I).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (sq_le_sq₀ ha (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) C.coe_nonneg) hr)).1
  calc
    F a ^ 2 ≤ ∑ b, F b ^ 2 :=
      Finset.single_le_sum (f := fun b => F b ^ 2)
        (fun b _ => sq_nonneg (F b)) (Finset.mem_univ a)
    _ ≤ W * (∑ I, Q I ^ 2) := hcompare
    _ ≤ (M : ℝ) * (∑ I, Q I ^ 2) :=
      mul_le_mul_of_nonneg_right hW (Finset.sum_nonneg fun I _ => sq_nonneg (Q I))
    _ ≤ (M : ℝ) * ((Fintype.card κ : ℝ) * ((C : ℝ) * r) ^ 2) :=
      mul_le_mul_of_nonneg_left hQsum M.coe_nonneg
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt hMr]
      ring

set_option maxHeartbeats 1600000 in
private theorem second_frame_bound {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (K : Set (Vec l)) (hK : IsCompact K) (hKi : K ⊆ (A.param i).source)
    (a : Fin 2 → Fin d) :
    ∃ B : ℝ≥0, ∀ (u : SmoothNormalSection A) p, p ∈ K →
      let f (q : Vec l) := (u.val (A.param i q)).val
      ‖linkFrameJet (A.param i) u.val 2 a p‖ ≤
        (B : ℝ) * (‖fderiv ℝ (fderiv ℝ f) p‖ + ‖fderiv ℝ f p‖) := by
  classical
  let x := A.param i
  let f (u : SmoothNormalSection A) (q : Vec l) := (u.val (x q)).val
  let D (u : SmoothNormalSection A) : Vec l → (Vec l →L[ℝ] Vec d) :=
    fderiv ℝ (f u)
  let H (u : SmoothNormalSection A) : Vec l → (Vec l →L[ℝ] Vec l →L[ℝ] Vec d) :=
    fderiv ℝ (D u)
  let r (u : SmoothNormalSection A) (p : Vec l) : ℝ := ‖H u p‖ + ‖D u p‖
  let W (p : Vec l) : ℝ := ∑ b : Fin 2 → Fin d, ∑ I : Fin 2 → Fin l,
    (∏ j : Fin 2, projectedChartCoeff x p (I j) (b j)) ^ 2
  obtain ⟨C, hC, hb⟩ :=
    LinkAtlas.exists_norm_linkChartJet_two_le_ambient_on_compact
      (l := l) (d := d) (Γ := Γ) A hsphere i K hK hKi
  obtain ⟨M, hM⟩ := second_frame_coefficient_sq_bound A hsphere i K hK hKi
  let chartConstant : ℝ≥0 := ⟨C, hC⟩
  let scale : ℝ := Real.sqrt ((M : ℝ) * (Fintype.card (Fin 2 → Fin l) : ℝ))
  let B : ℝ≥0 := ⟨scale * C, mul_nonneg (Real.sqrt_nonneg _) hC⟩
  refine ⟨B, ?_⟩
  intro u p hp
  let F (b : Fin 2 → Fin d) : ℝ := ‖linkFrameJet x u.val 2 b p‖
  let Q (I : Fin 2 → Fin l) : ℝ := ‖linkChartJet x u.val 2 p I‖
  have hr : 0 ≤ r u p := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hW : W p ≤ (M : ℝ) := hM p hp
  have hQ (I : Fin 2 → Fin l) : 0 ≤ Q I ∧ Q I ≤ (chartConstant : ℝ) * r u p := by
    refine ⟨norm_nonneg _, ?_⟩
    show ‖linkChartJet x u.val 2 p I‖ ≤ C * r u p
    exact hb u p hp I
  have hcompare : (∑ b, F b ^ 2) ≤ W p * (∑ I, Q I ^ 2) :=
    sum_norm_sq_linkFrameJet_le_chartJet x u.val 2 p
  change F a ≤ (B : ℝ) * r u p
  exact second_component_bound_of_sum_sq a F Q M chartConstant hr
    (show 0 ≤ F a from norm_nonneg _) hW hcompare hQ

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem second_ae_zero_on_compact_interior {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : LinkSobolev A 2)
    (hv : lowerLinkSobolevCLM A (show 1 ≤ 2 by decide) v = 0)
    (z : ℕ → LinkSobolev A 2) (hz : Tendsto z atTop (𝓝 v))
    (u : ℕ → SmoothNormalSection A)
    (hu : ∀ n (t : LinkJetIndex A 2), ∀ᵐ p ∂(volume : Measure (Vec l)),
      ((z n).val t) p = weightedJetComponent A (u n) t p)
    (i : Fin A.count) (a : Fin 2 → Fin d) (K : Set (Vec l))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∀ᵐ p ∂((volume : Measure (Vec l)).restrict (interior K)),
      (v.val ⟨⟨2, by decide⟩, i, a⟩) p = 0 := by
  let x := A.param i
  let U : Opens (Vec l) := ⟨interior K, isOpen_interior⟩
  let μ := (volume : Measure (Vec l)).restrict U
  let ν := (volume : Measure (Vec l)).restrict K
  have hμν : μ ≤ ν := Measure.restrict_mono interior_subset le_rfl
  have hU : (U : Set (Vec l)) ⊆ x.source := interior_subset.trans hKi
  let f (n : ℕ) (p : Vec l) : Vec d := (u n |>.val (x p)).val
  have hf (n : ℕ) : ContDiffOn ℝ 2 (f n) x.source := (u n).property i 2
  have hd (n : ℕ) (p : Vec l) (hp : p ∈ x.source) :
      ContDiffAt ℝ 1 (fderiv ℝ (f n)) p :=
    ((hf n).contDiffAt (x.open_source.mem_nhds hp)).fderiv_right (by decide)
  obtain ⟨C₁, hC₁⟩ :=
    A.exists_eLpNorm_fderiv_le_full_compact_chart hsphere (show 1 ≤ 1 by decide)
      i K hK hKi
  obtain ⟨C₂, hC₂⟩ :=
    A.exists_eLpNorm_fderiv_fderiv_le_full_compact_chart hsphere i K hK hKi
  let R := lowerLinkSobolevCLM A (show 1 ≤ 2 by decide)
  have hrep₁ (n : ℕ) (t : LinkJetIndex A 1) :
      ∀ᵐ p ∂(volume : Measure (Vec l)),
        ((R (z n)).val t) p = weightedJetComponent A (u n) t p := by
    let t' : LinkJetIndex A 2 :=
      ⟨⟨t.1.val, by have ht := t.1.isLt; omega⟩, t.2⟩
    change ∀ᵐ p ∂(volume : Measure (Vec l)),
      ((z n).val t') p = weightedJetComponent A (u n) t' p
    exact hu n t'
  have hb₁ (n : ℕ) : eLpNorm (fderiv ℝ (f n)) 2 μ ≤
      (C₁ : ℝ≥0∞) * ENNReal.ofReal ‖(R (z n)).val‖ :=
    (eLpNorm_mono_measure _ hμν).trans (hC₁ (u n) (R (z n)).val (hrep₁ n))
  have hb₂ (n : ℕ) : eLpNorm (fderiv ℝ (fderiv ℝ (f n))) 2 μ ≤
      (C₂ : ℝ≥0∞) * ENNReal.ofReal ‖z n‖ :=
    (eLpNorm_mono_measure _ hμν).trans (hC₂ (u n) (z n) (hu n))
  have hD (n : ℕ) : MemLp (fderiv ℝ (f n)) 2 μ := by
    refine second_memLp_of_bound ?_ (hb₁ n)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    have hc : ContinuousOn (fderiv ℝ (f n)) U := fun p hp =>
      (hd n p (hU hp)).continuousAt.continuousWithinAt
    exact hc.aestronglyMeasurable U.isOpen.measurableSet
  have hH (n : ℕ) : MemLp (fderiv ℝ (fderiv ℝ (f n))) 2 μ := by
    have hc : ContinuousOn (fderiv ℝ (fderiv ℝ (f n))) U := fun p hp =>
      ((hd n p (hU hp)).continuousAt_fderiv (by norm_num)).continuousWithinAt
    exact second_memLp_of_bound
      (μ := μ) (f := fderiv ℝ (fderiv ℝ (f n)))
      (hc.aestronglyMeasurable U.isOpen.measurableSet) (hb₂ n)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
  let D (n : ℕ) := (hD n).toLp (fderiv ℝ (f n))
  let H (n : ℕ) := (hH n).toLp (fderiv ℝ (fderiv ℝ (f n)))
  have hRlim : Tendsto (fun n => R (z n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n => R (z n)) atTop (𝓝 (R v)) :=
      (R.continuous.tendsto v).comp hz
    rwa [show R v = 0 from hv] at h
  have hDlim : Tendsto D atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim : Tendsto (fun n => (C₁ : ℝ) * ‖R (z n)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mp hRlim)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      second_norm_toLp_le (hD n) C₁ (norm_nonneg _) (hb₁ n)) hlim
  have hdist (m n : ℕ) : dist (H m) (H n) ≤ (C₂ : ℝ) * dist (z m) (z n) := by
    obtain ⟨w, hw, hwrep⟩ :=
      second_rep_sub A hsphere (u m) (u n) (z m).val (z n).val (hu m) (hu n)
    let F (p : Vec l) : Vec d := (w.val (x p)).val
    have hF : F = f m - f n := funext fun p => hw (x p)
    have hdf (p : Vec l) (hp : p ∈ x.source) :
        fderiv ℝ F p = fderiv ℝ (f m) p - fderiv ℝ (f n) p := by
      have hm := ((hf m).contDiffAt (x.open_source.mem_nhds hp)).differentiableAt
        (by norm_num)
      have hn := ((hf n).contDiffAt (x.open_source.mem_nhds hp)).differentiableAt
        (by norm_num)
      rw [hF]
      exact (hm.hasFDerivAt.sub hn.hasFDerivAt).fderiv
    have hhf (p : Vec l) (hp : p ∈ x.source) :
        fderiv ℝ (fderiv ℝ F) p =
          fderiv ℝ (fderiv ℝ (f m)) p - fderiv ℝ (fderiv ℝ (f n)) p := by
      have heq : fderiv ℝ F =ᶠ[𝓝 p] fderiv ℝ (f m) - fderiv ℝ (f n) := by
        have hsource : x.source ∈ 𝓝 p := x.open_source.mem_nhds hp
        exact Filter.mem_of_superset hsource fun q hq => hdf q hq
      have hm := (hd m p hp).differentiableAt one_ne_zero
      have hn := (hd n p hp).differentiableAt one_ne_zero
      have hsub := hm.hasFDerivAt.sub hn.hasFDerivAt
      first
      | exact (hsub.congr_of_eventuallyEq heq).fderiv
      | exact (hsub.congr_of_eventuallyEq heq.symm).fderiv
    have hae : ((H m - H n : Lp (Vec l →L[ℝ] Vec l →L[ℝ] Vec d) 2 μ) :
        Vec l → (Vec l →L[ℝ] Vec l →L[ℝ] Vec d)) =ᵐ[μ] fderiv ℝ (fderiv ℝ F) := by
      filter_upwards [Lp.coeFn_sub (H m) (H n), (hH m).coeFn_toLp,
        (hH n).coeFn_toLp, ae_restrict_mem (μ := (volume : Measure (Vec l)))
          U.isOpen.measurableSet] with p hs hm hn hp
      simp only [Pi.sub_apply] at hs
      exact hs.trans ((congrArg₂ (· - ·) hm hn).trans (hhf p (hU hp)).symm)
    have hrep : ∀ t : LinkJetIndex A 2, ∀ᵐ p ∂(volume : Measure (Vec l)),
        ((z m - z n).val t) p = weightedJetComponent A w t p := hwrep
    have hle : eLpNorm (fderiv ℝ (fderiv ℝ F)) 2 μ ≤
        (C₂ : ℝ≥0∞) * ENNReal.ofReal ‖z m - z n‖ :=
      (eLpNorm_mono_measure _ hμν).trans (hC₂ w (z m - z n) hrep)
    have hm : MemLp (fderiv ℝ (fderiv ℝ F)) 2 μ :=
      second_memLp_of_bound ((Lp.aestronglyMeasurable (H m - H n)).congr hae)
        hle (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    have heq : hm.toLp _ = H m - H n :=
      Lp.ext (hm.coeFn_toLp.trans hae.symm)
    rw [dist_eq_norm, dist_eq_norm, ← heq]
    exact second_norm_toLp_le hm C₂ (norm_nonneg _) hle
  have hCauchy : CauchySeq H := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hc : 0 < (C₂ : ℝ) + 1 := add_pos_of_nonneg_of_pos C₂.coe_nonneg zero_lt_one
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq
      (ε / ((C₂ : ℝ) + 1)) (div_pos hε hc)
    refine ⟨N, fun m hm n hn => (hdist m n).trans_lt ?_⟩
    calc
      (C₂ : ℝ) * dist (z m) (z n) ≤ ((C₂ : ℝ) + 1) * dist (z m) (z n) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < ε := by
        rw [mul_comm]
        exact (lt_div_iff₀ hc).mp (hN m hm n hn)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hG₀ := second_hessian_limit_zero U f (fun n => (hf n).mono hU) D H
    (fun n => (hD n).coeFn_toLp) (fun n => (hH n).coeFn_toLp) hDlim G hG
  have hHlim : Tendsto H atTop (𝓝 0) := hG₀ ▸ hG

  let t : LinkJetIndex A 2 := ⟨⟨2, by decide⟩, i, a⟩
  let L : LinkJetL2 A 2 →L[ℝ] Lp (Vec d) 2 μ :=
    (LpToLpRestrictCLM (Vec l) (Vec d) ℝ volume 2 U).comp
      (PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun _ : LinkJetIndex A 2 => Lp (Vec d) 2 volume) t)
  obtain ⟨B, hB⟩ := second_frame_bound A hsphere i K hK hKi a
  obtain ⟨b, hb⟩ := second_weight_bound A i hK hKi
  have hstored (n : ℕ) : ∀ᵐ p ∂μ, ‖L (z n).val p‖ ≤
      ((b * B : ℝ≥0) : ℝ) * (‖H n p‖ + ‖D n p‖) := by
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (U : Set (Vec l)) ((z n).val t),
      ae_restrict_of_ae (hu n t), (hD n).coeFn_toLp, (hH n).coeFn_toLp,
      ae_restrict_mem (μ := (volume : Measure (Vec l))) U.isOpen.measurableSet]
      with p hrestrict hjet hdp hhp hp
    change ‖(LpToLpRestrictCLM (Vec l) (Vec d) ℝ volume 2 U ((z n).val t)) p‖ ≤ _
    rw [hrestrict, hjet, hdp, hhp]
    change ‖(A.integrationCell i).indicator
      (fun q => Real.sqrt (Real.sqrt (linkChartMetric x q).det) •
        linkFrameJet x (u n).val 2 a q) p‖ ≤ _
    by_cases hcell : p ∈ A.integrationCell i
    · rw [Set.indicator_of_mem hcell, norm_smul, Real.norm_eq_abs,
        NNReal.coe_mul, mul_assoc]
      exact mul_le_mul (hb p (interior_subset hp)) (hB (u n) p (interior_subset hp))
        (norm_nonneg _) b.coe_nonneg
    · rw [Set.indicator_of_notMem hcell, norm_zero]
      exact mul_nonneg (b * B).coe_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hzero : Tendsto (fun n => L (z n).val) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => ‖H n‖ + ‖D n‖) atTop (𝓝 0) := by
      simpa only [add_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hHlim).add
        (tendsto_zero_iff_norm_tendsto_zero.mp hDlim)
    have hlim : Tendsto (fun n => ((b * B : ℝ≥0) : ℝ) * (‖H n‖ + ‖D n‖))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hsum
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => second_lp_norm_le_add (L (z n).val) (H n) (D n) (b * B) (hstored n))
        hlim)
  have hcont : Continuous (fun q : LinkSobolev A 2 => L q.val) :=
    L.continuous.comp continuous_subtype_val
  have hLv : L v.val = 0 := tendsto_nhds_unique ((hcont.tendsto v).comp hz) hzero
  have hrestr : LpToLpRestrictCLM (Vec l) (Vec d) ℝ volume 2 U (v.val t) = 0 := hLv
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (U : Set (Vec l)) (v.val t),
    Lp.coeFn_zero (Vec d) (2 : ℝ≥0∞) μ] with p hp h0
  rw [hrestr] at hp
  exact hp.symm.trans h0

private theorem second_chart_exhaustion {l : ℕ} (S : Set (Vec l)) (hS : IsOpen S) :
    ∃ K : ℕ → Set (Vec l), (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ S) ∧ ∀ p ∈ S, ∃ n, p ∈ interior (K n) := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let K (n : ℕ) : Set (Vec l) := Metric.closedBall 0 n ∩
    (⋃ q ∈ Sᶜ, Metric.ball q (r n))ᶜ
  refine ⟨K, ?_, ?_, ?_⟩
  · intro n
    have ho : IsOpen (⋃ q ∈ Sᶜ, Metric.ball q (r n)) :=
      isOpen_iUnion fun q => isOpen_iUnion fun _ => Metric.isOpen_ball
    exact (isCompact_closedBall (0 : Vec l) n).of_isClosed_subset
      (Metric.isClosed_closedBall.inter ho.isClosed_compl) Set.inter_subset_left
  · intro n p hp
    by_contra h
    exact hp.2 (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr
      ⟨h, Metric.mem_ball_self (hr n)⟩⟩)
  · intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS p hp
    obtain ⟨n, hn⟩ := exists_nat_gt (max (‖p‖ + 1) (2 / ε))
    have hn₁ := (le_max_left (‖p‖ + 1) (2 / ε)).trans_lt hn
    have hn₂ := (le_max_right (‖p‖ + 1) (2 / ε)).trans_lt hn
    have hrad : r n < ε / 2 := by
      have hnε := (div_lt_iff₀ hε).mp hn₂
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
      nlinarith only [hnε, hε]
    refine ⟨n, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine Filter.mem_of_superset (Metric.ball_mem_nhds p (lt_min zero_lt_one
      (half_pos hε))) ?_
    intro q hq
    have hq₁ := (Metric.mem_ball.mp hq).trans_le (min_le_left _ _)
    have hq₂ := (Metric.mem_ball.mp hq).trans_le (min_le_right _ _)
    refine ⟨?_, ?_⟩
    · apply Metric.mem_closedBall.mpr
      have htri := dist_triangle q p (0 : Vec l)
      rw [dist_zero_right p] at htri
      linarith only [htri, hq₁, hn₁]
    · intro hbad
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hbad
      obtain ⟨hyS, hqy⟩ := Set.mem_iUnion.mp hy
      have htri := dist_triangle y q p
      have hyq : dist y q < r n := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hqy
      apply hyS (hball (Metric.mem_ball.mpr ?_))
      linarith only [htri, hyq, hq₂, hrad]

/-- The order-zero value determines a completed second-order jet on a spherical link. -/
theorem lowerLinkSobolevCLM_zero_two_injective {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    Function.Injective (lowerLinkSobolevCLM A (show 0 ≤ 2 by decide)) := by
  classical
  apply (lowerLinkSobolevCLM A (show 0 ≤ 2 by decide)).toLinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  have hv₀ : lowerLinkSobolevCLM A (show 0 ≤ 2 by decide) v = 0 :=
    LinearMap.mem_ker.mp hv
  have hv₁ : lowerLinkSobolevCLM A (show 1 ≤ 2 by decide) v = 0 := by
    apply lowerLinkSobolevCLM_zero_one_injective A hsphere
    rw [map_zero]
    apply Subtype.ext
    change lowerLinkJet A (show 0 ≤ 1 by decide)
      (lowerLinkSobolevCLM A (show 1 ≤ 2 by decide) v) = (0 : LinkJetL2 A 0)
    rw [lowerLinkJet_lowerLinkSobolevCLM]
    exact congrArg Subtype.val hv₀
  have hvcl : v.val ∈ closure (smoothLinkJets A 2) := by
    have h : v.val ∈ closure
        ((Submodule.span ℝ (smoothLinkJets A 2) : Submodule ℝ (LinkJetL2 A 2)) :
          Set (LinkJetL2 A 2)) := v.property
    rwa [span_smoothLinkJets_eq A hsphere 2] at h
  obtain ⟨y, hy, hylim⟩ := mem_closure_iff_seq_limit.mp hvcl
  let z (n : ℕ) : LinkSobolev A 2 := ⟨y n, subset_closure (Submodule.subset_span (hy n))⟩
  let u (n : ℕ) : SmoothNormalSection A := Classical.choose (hy n)
  have hu (n : ℕ) (t : LinkJetIndex A 2) : ∀ᵐ p ∂(volume : Measure (Vec l)),
      ((z n).val t) p = weightedJetComponent A (u n) t p :=
    Classical.choose_spec (hy n) t
  have hz : Tendsto z atTop (𝓝 v) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hylim ε hε
    exact ⟨N, fun n hn => hN n hn⟩
  have hsecond (i : Fin A.count) (a : Fin 2 → Fin d) :
      v.val ⟨⟨2, by decide⟩, i, a⟩ = 0 := by
    let t : LinkJetIndex A 2 := ⟨⟨2, by decide⟩, i, a⟩
    obtain ⟨K, hK, hKi, hcover⟩ :=
      second_chart_exhaustion (A.param i).source (A.param i).open_source
    have hlocal (n : ℕ) : ∀ᵐ p ∂(volume : Measure (Vec l)),
        p ∈ interior (K n) → (v.val t) p = 0 :=
      (ae_restrict_iff' isOpen_interior.measurableSet).mp
        (second_ae_zero_on_compact_interior A hsphere v hv₁ z hz u hu i a
          (K n) (hK n) (hKi n))
    have hall : ∀ᵐ p ∂(volume : Measure (Vec l)),
        ∀ n : ℕ, p ∈ interior (K n) → (v.val t) p = 0 :=
      ae_all_iff.mpr hlocal
    apply Lp.ext
    filter_upwards [hall, ae_eq_zero_off_integrationCell_linkSobolev A v t,
      Lp.coeFn_zero (Vec d) (2 : ℝ≥0∞) (volume : Measure (Vec l))]
      with p hp hout hzero
    rw [hzero]
    by_cases hcell : p ∈ A.integrationCell i
    · have hsrc : p ∈ (A.param i).source := by
        simp only [LinkAtlas.integrationCell, Set.mem_inter_iff, Set.mem_diff,
          Set.mem_setOf_eq, Set.mem_preimage] at hcell
        tauto
      obtain ⟨n, hn⟩ := hcover p hsrc
      exact hp n hn
    · exact hout hcell
  have hvval : v.val = 0 := by
    ext t : 1
    rcases t with ⟨⟨j, hj⟩, i, a⟩
    rw [PiLp.zero_apply]
    by_cases hj₂ : j = 2
    · subst j
      exact hsecond i a
    · let t₁ : LinkJetIndex A 1 := ⟨⟨j, by omega⟩, i, a⟩
      have h := congrArg (fun w : LinkSobolev A 1 => w.val t₁) hv₁
      change v.val ⟨⟨j, hj⟩, i, a⟩ = (0 : LinkJetL2 A 1) t₁ at h
      simpa only [PiLp.zero_apply] using h
  have hvzero : v = 0 := Subtype.ext hvval
  rw [hvzero]
  exact (⊥ : Submodule ℝ (LinkSobolev A 2)).zero_mem

end

end Schauder
