import Schauder.Basic
import Schauder.PDE.Radial.Lifting.RadialLiftSourceIntegrability
import Schauder.PDE.Radial.Flux.RadialFluxCartesianIBP

namespace Schauder

open MeasureTheory Filter
open scoped ContDiff Topology

private theorem radialFlux_zero_off_tsupport
    {X F : Type*} [TopologicalSpace X] [Zero F] (f : X → F)
    {x : X} (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra h
  exact hx (subset_closure h)

private theorem radialFlux_fderiv_zero_off_tsupport
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : X → F)
    {x : X} (hx : x ∉ tsupport f) : fderiv ℝ f x = 0 := by
  have hn : (tsupport f)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
  have he : f =ᶠ[𝓝 x] (fun _ => (0 : F)) :=
    Filter.eventually_of_mem hn (fun _ hy => radialFlux_zero_off_tsupport f hy)
  have hz : HasFDerivAt (fun _ : X => (0 : F)) (0 : X →L[ℝ] F) x := by
    fun_prop
  exact (hz.congr_of_eventuallyEq he).fderiv

private theorem radialFlux_bound_of_compact
    {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    {K : Set X} (hK : IsCompact K) {f : X → F} (hf : Continuous f)
    (hout : ∀ x ∉ K, f x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.image hf.norm).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hC (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · rw [hout x hx, norm_zero]
    exact le_max_right _ _

private theorem radialFlux_coordinate_norm_le {k : ℕ} (x : Vec k) (i : Fin k) :
    ‖x i‖ ≤ ‖x‖ := by
  first
  | exact PiLp.norm_apply_le x i
  | exact PiLp.norm_apply_le (by norm_num) x i
  | rw [EuclideanSpace.norm_eq]
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    exact Finset.single_le_sum (fun a _ => sq_nonneg ‖x a‖) (Finset.mem_univ i)

private noncomputable def radialFlux_coordinate {k n : ℕ} (i : Fin k) :
    Vec k × Vec n →L[ℝ] ℝ :=
  let L : Vec k × Vec n →ₗ[ℝ] ℝ :=
    { toFun := fun p => p.1 i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  L.mkContinuous 1 (fun p => by
    change ‖p.1 i‖ ≤ 1 * max ‖p.1‖ ‖p.2‖
    rw [one_mul]
    exact (radialFlux_coordinate_norm_le p.1 i).trans (le_max_left _ _))

private theorem radialFlux_fderiv_mul_apply {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {f' g' : X →L[ℝ] ℝ} {x : X}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (v : X) :
    fderiv ℝ (fun z => f z * g z) x v = f x * g' v + g x * f' v := by
  change fderiv ℝ (f * g) x v = _
  rw [(hf.mul hg).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- A bounded radial flux has no extra first-order weak divergence supported on
a coordinate hyperplane, provided the inverse radial distance is integrable. -/
theorem radialFlux_weak_extend_across_hyperplane
    (k n d : ℕ) (hk : 2 ≤ k) (j : Fin k)
    (b q : Vec k × Vec n → Vec d) :
    let E := Vec k × Vec n
    let Ω : Set E := Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1
    let H : Set E := {p | p.1 j = 0}
    let μ := volume.restrict Ω
    let v : Fin k → E := fun i => (EuclideanSpace.single i 1, 0)
    let A : Fin k → E → Vec d := fun i p => (p.1 i / ‖p.1‖) • b p
    AEStronglyMeasurable b μ →
    (∃ M : ℝ, ∀ᵐ p ∂μ, ‖b p‖ ≤ M) →
    Integrable q μ →
    Integrable (fun p : E => ‖p.1‖⁻¹) μ →
    (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω \ H →
      (∫ p, φ p • q p ∂μ) =
        -(∫ p, ∑ i : Fin k, fderiv ℝ φ p (v i) • A i p ∂μ)) →
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p, φ p • q p ∂μ) =
        -(∫ p, ∑ i : Fin k, fderiv ℝ φ p (v i) • A i p ∂μ) := by
  dsimp only
  intro hb hbounded hq hinv hweak φ hφ hφc hφΩ
  let E := Vec k × Vec n
  let Ω : Set E := Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1
  let μ : Measure E := volume.restrict Ω
  let v : Fin k → E := fun i => (EuclideanSpace.single i 1, 0)
  let A (i : Fin k) (p : E) : Vec d := (p.1 i / ‖p.1‖) • b p
  let L : E →L[ℝ] ℝ := radialFlux_coordinate j
  let L₀ : E →ₗ[ℝ] ℝ := L.toLinearMap
  have hLv (i : Fin k) : L (v i) = if i = j then 1 else 0 := by
    change (EuclideanSpace.single i (1 : ℝ)) j = _
    by_cases h : i = j
    · subst i
      simp
    · simp [EuclideanSpace.single, Pi.single_apply, h, Ne.symm h]
  have hker : L₀.ker ≠ ⊤ := by
    intro ht
    have hm : v j ∈ L₀.ker := ht.symm ▸ Submodule.mem_top
    have hz : L (v j) = 0 := LinearMap.mem_ker.mp hm
    simp [hLv] at hz
  have hH : (volume : Measure E) (L₀.ker : Set E) = 0 := by
    letI : (volume : Measure E).IsAddHaarMeasure := by
      change ((volume : Measure (Vec k)).prod (volume : Measure (Vec n))).IsAddHaarMeasure
      infer_instance
    exact Measure.addHaar_submodule (volume : Measure E) L₀.ker hker
  have hLne : ∀ᵐ p ∂μ, L p ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    have hset : {p : E | ¬ L p ≠ 0} = (L₀.ker : Set E) := by
      ext p
      change (¬ L₀ p ≠ 0) ↔ p ∈ L₀.ker
      rw [LinearMap.mem_ker, not_not]
    rw [hset]
    exact hH
  let K : Set E := Metric.closedBall (0 : Vec k) 1 ×ˢ Metric.closedBall (0 : Vec n) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hΩK : Ω ⊆ K := fun _ hp =>
    ⟨Metric.ball_subset_closedBall hp.1, Metric.ball_subset_closedBall hp.2⟩
  letI : IsFiniteMeasure μ :=
    ⟨by
      change volume.restrict Ω Set.univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hΩK).trans_lt hK.measure_lt_top⟩
  obtain ⟨M₀, hM₀⟩ := hbounded
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbM : ∀ᵐ p ∂μ, ‖b p‖ ≤ M :=
    hM₀.mono fun _ hp => hp.trans (le_max_left _ _)
  have hrad : Continuous (fun p : E => ‖p.1‖) := continuous_fst.norm
  have hA (i : Fin k) : AEStronglyMeasurable (A i) μ := by
    have hc : Continuous (fun p : E => p.1 i) :=
      (radialFlux_coordinate i : E →L[ℝ] ℝ).continuous
    exact (hc.measurable.div hrad.measurable).aestronglyMeasurable.smul hb
  have hAnorm (p : E) (hp : ‖b p‖ ≤ M) (i : Fin k) : ‖A i p‖ ≤ M := by
    by_cases hz : p.1 = 0
    · simp [A, hz, hM]
    · have hr : 0 < ‖p.1‖ := norm_pos_iff.mpr hz
      have hc : ‖p.1 i / ‖p.1‖‖ ≤ 1 := by
        rw [norm_div, Real.norm_of_nonneg hr.le]
        exact (div_le_iff₀ hr).2 (by
          simpa only [one_mul] using radialFlux_coordinate_norm_le p.1 i)
      calc
        ‖A i p‖ = ‖p.1 i / ‖p.1‖‖ * ‖b p‖ := norm_smul _ _
        _ ≤ 1 * ‖b p‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
        _ ≤ M := by simpa only [one_mul] using hp
  have hφ' : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨P, hP, hφP⟩ := radialFlux_bound_of_compact hφc hφ.continuous
    (fun _ hx => radialFlux_zero_off_tsupport φ hx)
  obtain ⟨D, hD, hφD⟩ := radialFlux_bound_of_compact hφc hφ'
    (fun _ hx => radialFlux_fderiv_zero_off_tsupport φ hx)

  let ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hψ : ContDiff ℝ ∞ (ψ : ℝ → ℝ) := ψ.contDiff
  have hψone (x : ℝ) (hx : |x| ≤ 1) : ψ x = 1 := by
    apply ψ.one_of_mem_closedBall
    change dist x 0 ≤ 1
    simpa only [Real.dist_eq, sub_zero] using hx
  let B : Set ℝ := Metric.closedBall 0 2
  have hψsupp : tsupport (ψ : ℝ → ℝ) ⊆ B := by
    apply closure_minimal _ Metric.isClosed_closedBall
    rw [ψ.support_eq]
    exact Metric.ball_subset_closedBall
  let ψ' (x : ℝ) : ℝ := fderiv ℝ (ψ : ℝ → ℝ) x 1
  have hψ' : Continuous ψ' :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψzero (x : ℝ) (hx : x ∉ B) : ψ x = 0 :=
    radialFlux_zero_off_tsupport _ (fun hm => hx (hψsupp hm))
  have hψ'zero (x : ℝ) (hx : x ∉ B) : ψ' x = 0 := by
    have hz := radialFlux_fderiv_zero_off_tsupport (ψ : ℝ → ℝ)
      (fun hm => hx (hψsupp hm))
    simp only [ψ', hz, ContinuousLinearMap.zero_apply]
  obtain ⟨U, hU, hψU⟩ := radialFlux_bound_of_compact
    (isCompact_closedBall (0 : ℝ) 2) hψ.continuous hψzero
  obtain ⟨W, hW, hψW⟩ := radialFlux_bound_of_compact
    (isCompact_closedBall (0 : ℝ) 2) hψ' hψ'zero

  -- The scale is the reciprocal of ε; multiplying by it avoids division
  -- in the chain rule.
  let s (l : ℕ) : ℝ := (l : ℝ) + 1
  let t (l : ℕ) (p : E) : ℝ := s l * L p
  let η (l : ℕ) (p : E) : ℝ := 1 - ψ (t l p)
  let χ (l : ℕ) (p : E) : ℝ := φ p * η l p
  let F (p : E) : Vec d := φ p • q p
  let G (p : E) : Vec d := ∑ i : Fin k, fderiv ℝ φ p (v i) • A i p
  let J (l : ℕ) (p : E) : Vec d :=
    (-(φ p * (ψ' (t l p) * t l p)) * ‖p.1‖⁻¹) • b p
  have ht (l : ℕ) : ContDiff ℝ ∞ (t l) := contDiff_const.mul L.contDiff
  have hη (l : ℕ) : ContDiff ℝ ∞ (η l) := contDiff_const.sub (hψ.comp (ht l))
  have hχ (l : ℕ) : ContDiff ℝ ∞ (χ l) := hφ.mul (hη l)
  have hsupp (l : ℕ) : tsupport (χ l) ⊆ tsupport φ := by
    apply closure_mono
    intro p hp
    change χ l p ≠ 0 at hp
    change φ p ≠ 0
    intro hz
    exact hp (by simp only [χ, hz, zero_mul])
  have hχc (l : ℕ) : HasCompactSupport (χ l) :=
    hφc.of_isClosed_subset isClosed_closure (hsupp l)
  have hband (l : ℕ) : tsupport (χ l) ⊆ {p | 1 ≤ |t l p|} := by
    apply closure_minimal _ (isClosed_le continuous_const (ht l).continuous.abs)
    intro p hp
    change χ l p ≠ 0 at hp
    change 1 ≤ |t l p|
    exact le_of_not_gt fun h => hp (by simp only [χ, η, hψone _ h.le, sub_self, mul_zero])
  have hχΩ (l : ℕ) : tsupport (χ l) ⊆ Ω \ {p : E | p.1 j = 0} := by
    intro p hp
    refine ⟨hφΩ (hsupp l hp), ?_⟩
    intro hz
    have hp' := hband l hp
    change 1 ≤ |s l * L p| at hp'
    change L p = 0 at hz
    rw [hz, mul_zero, abs_zero] at hp'
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hp'

  have hχderiv (l : ℕ) (p : E) (i : Fin k) :
      fderiv ℝ (χ l) p (v i) =
        η l p * fderiv ℝ φ p (v i) -
          φ p * (ψ' (t l p) * (s l * L (v i))) := by
    have ht' : HasFDerivAt (t l) (s l • L) p := (s l • L).hasFDerivAt
    have hψt : HasDerivAt (ψ : ℝ → ℝ) (ψ' (t l p)) (t l p) :=
      (hψ.differentiable (by simp) _).hasFDerivAt.hasDerivAt
    have hconst : HasFDerivAt (fun _ : E => (1 : ℝ)) (0 : E →L[ℝ] ℝ) p := by
      fun_prop
    have hη' : HasFDerivAt (η l) (0 - ψ' (t l p) • (s l • L)) p :=
      hconst.sub (hψt.comp_hasFDerivAt p ht')
    have hφp : HasFDerivAt φ (fderiv ℝ φ p) p :=
      (hφ.differentiable (by simp) p).hasFDerivAt
    change fderiv ℝ (fun z => φ z * η l z) p (v i) = _
    rw [radialFlux_fderiv_mul_apply hφp hη' (v i)]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hsplit (l : ℕ) (p : E) :
      (∑ i : Fin k, fderiv ℝ (χ l) p (v i) • A i p) = η l p • G p + J l p := by
    have hcol (i : Fin k) :
        fderiv ℝ (χ l) p (v i) • A i p =
          η l p • (fderiv ℝ φ p (v i) • A i p) +
            (if i = j then J l p else 0) := by
      rw [hχderiv, sub_smul, mul_smul]
      by_cases hi : i = j
      · subst i
        rw [hLv, if_pos rfl, mul_one, if_pos rfl, sub_eq_add_neg]
        congr 1
        rw [← neg_smul]
        simp only [A, J, t, div_eq_mul_inv, smul_smul]
        change (- (φ p * (ψ' (t l p) * s l)) * (L p * ‖p.1‖⁻¹)) • b p =
          (-(φ p * (ψ' (t l p) * (s l * L p))) * ‖p.1‖⁻¹) • b p
        congr 1
        ring
      · simp only [hLv, if_neg hi, mul_zero, zero_smul, sub_zero, add_zero]
    simp only [hcol, Finset.sum_add_distrib, ← Finset.smul_sum, G]
    simp

  have hηU (l : ℕ) (p : E) : ‖η l p‖ ≤ 1 + U := by
    calc
      ‖η l p‖ ≤ ‖(1 : ℝ)‖ + ‖ψ (t l p)‖ := norm_sub_le _ _
      _ ≤ 1 + U := by rw [norm_one]; exact add_le_add le_rfl (hψU _)
  have hGnorm (p : E) (hp : ‖b p‖ ≤ M) :
      ‖G p‖ ≤ ∑ i : Fin k, (D * ‖v i‖) * M := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul]
    exact mul_le_mul
      (((fderiv ℝ φ p).le_opNorm (v i)).trans
        (mul_le_mul_of_nonneg_right (hφD p) (norm_nonneg _)))
      (hAnorm p hp i) (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))
  have hJnorm (l : ℕ) (p : E) (hp : ‖b p‖ ≤ M) :
      ‖J l p‖ ≤ (P * (W * 2) * M) * ‖p.1‖⁻¹ := by
    have hw : ‖ψ' (t l p) * t l p‖ ≤ W * 2 := by
      by_cases hx : t l p ∈ B
      · have hx' : ‖t l p‖ ≤ 2 := by
          simpa only [B, Metric.mem_closedBall, dist_zero_right] using hx
        rw [norm_mul]
        exact mul_le_mul (hψW _) hx' (norm_nonneg _) hW
      · rw [hψ'zero _ hx, zero_mul, norm_zero]
        positivity
    have hr : 0 ≤ ‖p.1‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    calc
      ‖J l p‖ = (‖φ p‖ * ‖ψ' (t l p) * t l p‖ * ‖p.1‖⁻¹) * ‖b p‖ := by
        simp only [J, norm_smul, norm_mul, norm_neg, Real.norm_of_nonneg hr]
      _ ≤ (P * (W * 2) * ‖p.1‖⁻¹) * M := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul (hφP p) hw (norm_nonneg _) hP) hr)
          hp (norm_nonneg _) (mul_nonneg (mul_nonneg hP (by positivity)) hr)
      _ = _ := by ring

  have hFm : AEStronglyMeasurable F μ :=
    hφ.continuous.aestronglyMeasurable.smul hq.aestronglyMeasurable
  have hGm : AEStronglyMeasurable G μ := by
    have hm (i : Fin k) :
        AEStronglyMeasurable (fun p => fderiv ℝ φ p (v i) • A i p) μ :=
      (hφ'.clm_apply continuous_const).aestronglyMeasurable.smul (hA i)
    exact Finset.univ.aestronglyMeasurable_fun_sum (fun i _ => hm i)
  have hJm (l : ℕ) : AEStronglyMeasurable (J l) μ := by
    have hc : Continuous (fun p => -(φ p * (ψ' (t l p) * t l p))) :=
      (hφ.continuous.mul ((hψ'.comp (ht l).continuous).mul (ht l).continuous)).neg
    exact (hc.measurable.mul hrad.measurable.inv).aestronglyMeasurable.smul hb
  have hηFm (l : ℕ) : AEStronglyMeasurable (fun p => η l p • F p) μ :=
    (hη l).continuous.aestronglyMeasurable.smul hFm
  have hηGm (l : ℕ) : AEStronglyMeasurable (fun p => η l p • G p) μ :=
    (hη l).continuous.aestronglyMeasurable.smul hGm

  let C : ℝ := ∑ i : Fin k, (D * ‖v i‖) * M
  have hFb : Integrable (fun p => ((1 + U) * P) * ‖q p‖) μ :=
    hq.norm.const_mul _
  have hGb : Integrable (fun _ : E => (1 + U) * C) μ := integrable_const _
  have hJb : Integrable (fun p => (P * (W * 2) * M) * ‖p.1‖⁻¹) μ :=
    hinv.const_mul _
  have hFdom (l : ℕ) : ∀ᵐ p ∂μ, ‖η l p • F p‖ ≤ ((1 + U) * P) * ‖q p‖ :=
    Filter.Eventually.of_forall fun p => by
      simp only [F, norm_smul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hηU l p) (hφP p) (norm_nonneg _) (by positivity)) (norm_nonneg _)
  have hGdom (l : ℕ) : ∀ᵐ p ∂μ, ‖η l p • G p‖ ≤ (1 + U) * C :=
    hbM.mono fun p hp => by
      rw [norm_smul]
      exact mul_le_mul (hηU l p) (hGnorm p hp) (norm_nonneg _) (by positivity)
  have hJdom (l : ℕ) : ∀ᵐ p ∂μ, ‖J l p‖ ≤ (P * (W * 2) * M) * ‖p.1‖⁻¹ :=
    hbM.mono fun p hp => hJnorm l p hp
  have hGi (l : ℕ) : Integrable (fun p => η l p • G p) μ :=
    hGb.mono' (hηGm l) (hGdom l)
  have hJi (l : ℕ) : Integrable (J l) μ := hJb.mono' (hJm l) (hJdom l)

  have hoff (p : E) (hp : L p ≠ 0) : ∀ᶠ l : ℕ in atTop, t l p ∉ B := by
    have ha : 0 < |L p| := abs_pos.mpr hp
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / |L p|)
    filter_upwards [eventually_ge_atTop N] with l hl
    have hl' : (N : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hs : 2 / |L p| < s l := by dsimp [s]; linarith only [hN, hl']
    have hx : 2 < |t l p| := by
      change 2 < |s l * L p|
      rw [abs_mul, abs_of_nonneg (by dsimp [s]; positivity)]
      exact (div_lt_iff₀ ha).mp hs
    simpa only [B, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] using hx
  have hηevent (p : E) (hp : L p ≠ 0) : ∀ᶠ l in atTop, η l p = 1 :=
    (hoff p hp).mono fun _ hl => by simp only [η, hψzero _ hl, sub_zero]
  have hFlim : ∀ᵐ p ∂μ, Tendsto (fun l => η l p • F p) atTop (𝓝 (F p)) :=
    hLne.mono fun p hp => by
      have he : (fun _ : ℕ => F p) =ᶠ[atTop] (fun l => η l p • F p) :=
        (hηevent p hp).mono fun l hl => by
          change F p = η l p • F p
          rw [hl, one_smul]
      exact tendsto_const_nhds.congr' he
  have hGlim : ∀ᵐ p ∂μ, Tendsto (fun l => η l p • G p) atTop (𝓝 (G p)) :=
    hLne.mono fun p hp => by
      have he : (fun _ : ℕ => G p) =ᶠ[atTop] (fun l => η l p • G p) :=
        (hηevent p hp).mono fun l hl => by
          change G p = η l p • G p
          rw [hl, one_smul]
      exact tendsto_const_nhds.congr' he
  have hJlim : ∀ᵐ p ∂μ, Tendsto (fun l => J l p) atTop (𝓝 0) :=
    hLne.mono fun p hp => by
      have he : (fun _ : ℕ => (0 : Vec d)) =ᶠ[atTop] (fun l => J l p) :=
        (hoff p hp).mono fun _ hl => by
          simp only [J, hψ'zero _ hl, zero_mul, mul_zero, neg_zero, zero_smul]
      exact tendsto_const_nhds.congr' he
  have hFI := tendsto_integral_of_dominated_convergence _ hηFm hFb hFdom hFlim
  have hGI := tendsto_integral_of_dominated_convergence _ hηGm hGb hGdom hGlim
  have hJI := tendsto_integral_of_dominated_convergence _ hJm hJb hJdom hJlim
  have htest (l : ℕ) :
      (∫ p, η l p • F p ∂μ) +
        ((∫ p, η l p • G p ∂μ) + ∫ p, J l p ∂μ) = 0 := by
    have h := hweak (χ l) (hχ l) (hχc l) (hχΩ l)
    change (∫ p, χ l p • q p ∂μ) =
      -(∫ p, ∑ i : Fin k, fderiv ℝ (χ l) p (v i) • A i p ∂μ) at h
    have hleft : (fun p => χ l p • q p) = fun p => η l p • F p := by
      funext p
      simp only [χ, F, smul_smul, mul_comm]
    rw [hleft, integral_congr_ae (Filter.Eventually.of_forall (hsplit l)),
      integral_add (hGi l) (hJi l)] at h
    rw [h, neg_add_cancel]
  have hsum := hFI.add (hGI.add hJI)
  have hz := hsum.congr' (Filter.Eventually.of_forall htest)
  have hlimit :
      (∫ p, F p ∂μ) + ((∫ p, G p ∂μ) + ∫ p : E, (0 : Vec d) ∂μ) = 0 :=
    tendsto_nhds_unique hz tendsto_const_nhds
  rw [integral_zero, add_zero] at hlimit
  change (∫ p, F p ∂μ) = -(∫ p, G p ∂μ)
  calc
    (∫ p, F p ∂μ) =
        ((∫ p, F p ∂μ) + ∫ p, G p ∂μ) - ∫ p, G p ∂μ :=
      (add_sub_cancel_right _ _).symm
    _ = _ := by rw [hlimit, zero_sub]

end Schauder
