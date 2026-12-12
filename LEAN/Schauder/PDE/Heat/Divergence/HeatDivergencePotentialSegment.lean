import Schauder.PDE.Heat.Divergence.HeatDivergenceSquareTimeSegmentFubini
import Schauder.PDE.Heat.Convolution.HeatGradientSourceSegmentIntegral
import Schauder.PDE.Heat.Divergence.HeatDivergenceBoundedFlux
import Schauder.PDE.Heat.Hessian.HeatHessianUnitTimeSinglePoint

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators NNReal

private theorem potential_gaussian_contDiff (n : ℕ) :
    ContDiff ℝ 2 (heatGaussian : Vec n → ℝ) := by
  have hsq : ContDiff ℝ 2 (fun z : Vec n => ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
  have harg : ContDiff ℝ 2 (fun z : Vec n => -(‖z‖ ^ 2) / 4) := by
    simp only [div_eq_mul_inv]
    exact hsq.neg.mul contDiff_const
  exact Real.contDiff_exp.comp harg

private theorem potential_kernel_contDiff (n : ℕ) (t : ℝ) :
    ContDiff ℝ 2 (heatKernel t : Vec n → ℝ) := by
  change ContDiff ℝ 2 (fun z : Vec n =>
    ((Real.sqrt t ^ n) * (∫ y : Vec n, heatGaussian y))⁻¹ *
      heatGaussian ((Real.sqrt t)⁻¹ • z))
  let L : Vec n →L[ℝ] Vec n :=
    (Real.sqrt t)⁻¹ • ContinuousLinearMap.id ℝ (Vec n)
  have hL : ContDiff ℝ 2 (fun z : Vec n => (Real.sqrt t)⁻¹ • z) :=
    L.contDiff
  exact contDiff_const.mul ((potential_gaussian_contDiff n).comp hL)

private theorem potential_heat_hessian_apply {n : ℕ} (t : ℝ) (w a b : Vec n) :
    (fderiv ℝ (fderiv ℝ (heatKernel t)) w a) b =
      fderiv ℝ (fun z : Vec n => fderiv ℝ (heatKernel t) z b) w a := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (heatKernel t : Vec n → ℝ)) :=
    (potential_kernel_contDiff n t).fderiv_right (by norm_num)
  have heval := ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp w
    (hD.differentiable one_ne_zero w).hasFDerivAt).fderiv
  exact (congrArg (fun L : Vec n →L[ℝ] ℝ => L a) heval).symm

private theorem potential_gradient_profile {n : ℕ} (t : ℝ) (w : Vec n) :
    let a := (Real.sqrt t)⁻¹
    let c := ((Real.sqrt t ^ n) * (∫ z : Vec n, heatGaussian z))⁻¹
    fderiv ℝ (heatKernel t) w = (c * a) • fderiv ℝ heatGaussian (a • w) := by
  intro a c
  let L : Vec n →L[ℝ] Vec n := a • ContinuousLinearMap.id ℝ (Vec n)
  have hL (z : Vec n) : L z = a • z := rfl
  have hd := (((potential_gaussian_contDiff n).differentiable
    (by norm_num) (L w)).hasFDerivAt.comp w L.hasFDerivAt).const_mul c
  change HasFDerivAt (fun z : Vec n => c * heatGaussian (L z)) _ w at hd
  change fderiv ℝ (fun z : Vec n => c * heatGaussian (L z)) w = _
  rw [hd.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, hL, map_smul, smul_smul]

private theorem potential_integrable_dilation {n : ℕ} (U : Vec n → ℝ)
    (hU : Integrable U) {a : ℝ} (ha : a ≠ 0) :
    Integrable (fun z : Vec n => U (a • z)) := by
  open MeasureTheory.Measure in
  rw [integrable_comp_smul_iff] <;> assumption

private theorem potential_fixed_time_profiles {n : ℕ} {t : ℝ} (ht : 0 < t)
    (b h : Vec n) :
    let k (w : Vec n) := fderiv ℝ (heatKernel t) w b
    ContDiff ℝ 1 k ∧ Integrable k ∧ Integrable (fun w => fderiv ℝ k w h) := by
  intro k
  have hK : ContDiff ℝ 1 (fderiv ℝ (heatKernel t : Vec n → ℝ)) :=
    (potential_kernel_contDiff n t).fderiv_right (by norm_num)
  have hk : ContDiff ℝ 1 k :=
    (ContinuousLinearMap.apply ℝ ℝ b).contDiff.comp hK
  let a := (Real.sqrt t)⁻¹
  let c := ((Real.sqrt t ^ n) * (∫ z : Vec n, heatGaussian z))⁻¹
  let U (w : Vec n) := fderiv ℝ heatGaussian w b
  have ha : a ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.2 ht)).ne'
  have hUdiff : ContDiff ℝ 1 U := by
    have hD : ContDiff ℝ 1 (fderiv ℝ (heatGaussian : Vec n → ℝ)) :=
      (potential_gaussian_contDiff n).fderiv_right (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ b).contDiff.comp hD
  have hk_eq : k = fun w => (c * a) * U (a • w) := by
    funext w
    change fderiv ℝ (heatKernel t) w b = _
    rw [potential_gradient_profile t w]
    rfl
  have hU : Integrable U := by
    rcases subsingleton_or_nontrivial (Vec n) with hsub | hnt
    · letI := hsub
      simp [U, show b = 0 from Subsingleton.elim b 0]
    · letI := hnt
      simpa only [U, Real.rpow_zero, mul_one] using
        integrable_heatGaussian_gradient_moment (s := 0) le_rfl b
  have hdU : Integrable (fun w : Vec n => fderiv ℝ U w h) := by
    rcases subsingleton_or_nontrivial (Vec n) with hsub | hnt
    · letI := hsub
      simp [show h = 0 from Subsingleton.elim h 0]
    · letI := hnt
      simpa only [U, Real.rpow_zero, mul_one] using
        integrable_heatGaussian_hessian_moment (s := 0) le_rfl b h
  have hdk (w : Vec n) :
      fderiv ℝ k w h = ((c * a) * a) * fderiv ℝ U (a • w) h := by
    let L : Vec n →L[ℝ] Vec n := a • ContinuousLinearMap.id ℝ (Vec n)
    have hL (z : Vec n) : L z = a • z := rfl
    have hd := (((hUdiff.differentiable one_ne_zero (L w)).hasFDerivAt).comp
      w L.hasFDerivAt).const_mul (c * a)
    change HasFDerivAt (fun z : Vec n => (c * a) * U (L z)) _ w at hd
    rw [hk_eq]
    change fderiv ℝ (fun z : Vec n => (c * a) * U (L z)) w h = _
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hL, map_smul, smul_eq_mul] <;> ring
  refine ⟨hk, ?_, ?_⟩
  · rw [hk_eq]
    exact (potential_integrable_dilation U hU ha).const_mul (c * a)
  · simp_rw [hdk]
    exact (potential_integrable_dilation _ hdU ha).const_mul ((c * a) * a)

private theorem potential_integral_translate {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : Vec n) (g : Vec n → E) (hg : Continuous g) :
    (∫ z : Vec n, g (p - z)) = ∫ z : Vec n, g z := by
  exact integral_sub_left_eq_self g volume p

private theorem potential_integrable_translate {n : ℕ} (p : Vec n)
    (g : Vec n → ℝ) (hg : Integrable g) :
    Integrable (fun z : Vec n => g (p - z)) := by
  exact hg.comp_sub_left p

private theorem potential_integrable_convolution_slice {n m : ℕ}
    (g : Vec n → ℝ) (hg : Continuous g) (hgi : Integrable g)
    (A : Vec n → Vec m) (hA : Continuous A) (B : ℝ)
    (hB : ∀ z, ‖A z‖ ≤ B) (p : Vec n) :
    Integrable (fun z : Vec n => g (p - z) • A z) := by
  have hi := (potential_integrable_translate p g hgi).norm.const_mul B
  have hc : Continuous (fun z : Vec n => g (p - z) • A z) :=
    (hg.comp (continuous_const.sub continuous_id)).smul hA
  refine hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_smul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _)

private theorem potential_integrable_convolution_segment {n m : ℕ}
    (g : Vec n → ℝ) (hg : Continuous g) (hgi : Integrable g)
    (A : Vec n → Vec m) (hA : Continuous A) (B : ℝ)
    (hB : ∀ z, ‖A z‖ ≤ B) (x h : Vec n) (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    Integrable (fun q : ℝ × Vec n => g (x + q.1 • h - q.2) • A q.2)
      (μ.prod volume) := by
  let Q (q : ℝ × Vec n) := g (x + q.1 • h - q.2)
  have hQ : Continuous Q :=
    hg.comp ((continuous_const.add (continuous_fst.smul continuous_const)).sub continuous_snd)
  have hmajor : Integrable (fun q => ‖Q q‖) (μ.prod volume) := by
    refine (integrable_prod_iff hQ.norm.aestronglyMeasurable).2
      ⟨ae_of_all _ (fun r => (potential_integrable_translate (x + r • h) g hgi).norm), ?_⟩
    have heq (r : ℝ) :
        (∫ z : Vec n, ‖‖Q (r, z)‖‖) = ∫ z : Vec n, ‖g z‖ := by
      simpa only [Q, Real.norm_of_nonneg (norm_nonneg _)] using
        potential_integral_translate (x + r • h) (fun z => ‖g z‖) hg.norm
    simp_rw [heq]
    exact integrable_const _
  refine (hmajor.const_mul B).mono'
    (hQ.smul (hA.comp continuous_snd)).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  change ‖Q q • A q.2‖ ≤ B * ‖Q q‖
  rw [norm_smul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB q.2) (norm_nonneg _)

private theorem potential_segment_restrict :
    (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) =
      volume.restrict (Ioc (0 : ℝ) 1) := by
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc

private theorem potential_fixed_time_segment {n m : ℕ} {t : ℝ} (ht : 0 < t)
    (A : Vec n → Vec m) (hA : Continuous A) (B : ℝ)
    (hB : ∀ z, ‖A z‖ ≤ B) (x h b : Vec n) :
    let k (w : Vec n) := fderiv ℝ (heatKernel t) w b
    (∫ z : Vec n, k (x + h - z) • A z) - (∫ z : Vec n, k (x - z) • A z) =
      ∫ r in Ioo (0 : ℝ) 1, ∫ z : Vec n, fderiv ℝ k (x + r • h - z) h • A z := by
  intro k
  obtain ⟨hk, hki, hdi⟩ := potential_fixed_time_profiles ht b h
  have hd : Continuous (fun w : Vec n => fderiv ℝ k w h) :=
    (hk.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let μ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  letI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hj := potential_integrable_convolution_segment _ hd hdi A hA B hB x h μ
  let L (z : Vec n) : ℝ →L[ℝ] Vec m :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (A z)
  have hstep :=
    integral_convolution_sub_eq_segment_integral (μ := (volume : Measure (Vec n)))
      k hk L (x + h) x
  have hdir : x + h - x = h := by abel
  simp only [hdir, L, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, sub_smul] at hstep
  rw [← integral_sub
    (potential_integrable_convolution_slice k hk.continuous hki A hA B hB (x + h))
    (potential_integrable_convolution_slice k hk.continuous hki A hA B hB x)]
  refine hstep.trans ?_
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← potential_segment_restrict]
  exact (integral_integral_swap
    (f := fun r z => fderiv ℝ k (x + r • h - z) h • A z) hj).symm

private theorem potential_integrable_value {n m : ℕ}
    (e : Fin n → Vec n) (he : ∀ i, ‖e i‖ ≤ 1)
    (F : Fin n → Vec n → Vec m) (hF : ∀ i, Continuous (F i))
    (B : ℝ≥0) (hB : ∀ i z, ‖F i z‖ ≤ (B : ℝ)) (p : Vec n) :
    IntegrableOn (fun s : ℝ => (2 * s) • ∑ i : Fin n, ∫ z : Vec n,
      fderiv ℝ (heatKernel (s ^ 2)) (p - z) (e i) • F i z) (Ioo 0 1) := by
  let μ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  let a (s : ℝ) := (Real.sqrt (s ^ 2))⁻¹
  let c (s : ℝ) := (Real.sqrt (s ^ 2) ^ n * (∫ z : Vec n, heatGaussian z))⁻¹
  let Q (i : Fin n) (q : ℝ × Vec n) :=
    ((c q.1 * a q.1) * fderiv ℝ heatGaussian (a q.1 • (p - q.2)) (e i)) • F i q.2
  have hsqrt : Measurable (fun s : ℝ => Real.sqrt (s ^ 2)) :=
    Real.continuous_sqrt.measurable.comp (measurable_id.pow_const 2)
  have ha : Measurable a := measurable_inv.comp hsqrt
  have hc : Measurable c :=
    measurable_inv.comp ((hsqrt.pow_const n).mul measurable_const)
  have hD := (potential_gaussian_contDiff n).continuous_fderiv (by norm_num)
  have hQ (i : Fin n) : StronglyMeasurable (Q i) := by
    have harg : Measurable (fun q : ℝ × Vec n => a q.1 • (p - q.2)) :=
      (ha.comp measurable_fst).smul (measurable_const.sub measurable_snd)
    have hprof : Continuous (fun w : Vec n => fderiv ℝ heatGaussian w (e i)) :=
      hD.clm_apply continuous_const
    exact (((hc.mul ha).comp measurable_fst).mul
      (hprof.measurable.comp harg)).stronglyMeasurable.smul
      ((hF i).stronglyMeasurable.comp_measurable measurable_snd)
  have hQeq (i : Fin n) (s : ℝ) (z : Vec n) :
      Q i (s, z) = fderiv ℝ (heatKernel (s ^ 2)) (p - z) (e i) • F i z := by
    simp only [Q, potential_gradient_profile, c, a, smul_apply, smul_eq_mul]
  have hmeas : StronglyMeasurable (fun s : ℝ => (2 * s) • ∑ i : Fin n,
      ∫ z : Vec n, fderiv ℝ (heatKernel (s ^ 2)) (p - z) (e i) • F i z) := by
    simp_rw [← hQeq]
    exact (measurable_const.mul measurable_id).stronglyMeasurable.smul
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ =>
        (hQ i).integral_prod_right' (ν := (volume : Measure (Vec n))))
  let J := ∫ z : Vec n, ‖fderiv ℝ (heatKernel 1) z‖
  let C := ∑ _i : Fin n, (B : ℝ)
  letI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  refine (integrable_const (μ := μ) (2 * J * C)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioo (0 : ℝ) 1) measurableSet_Ioo] with s hs
  have hspos : 0 < s := hs.1
  let g (z : Vec n) := ∑ i : Fin n,
    fderiv ℝ (heatKernel (s ^ 2)) z (e i) • F i (p - z)
  have hgb := (norm_heatKernel_divergence_convolution_le_bounded_flux
    (pow_pos hspos 2) p e he F hF (fun _ => (B : ℝ)) (fun _ => B.coe_nonneg) hB).2
  change ‖∫ z : Vec n, g z‖ ≤ (Real.sqrt (s ^ 2))⁻¹ * J * C at hgb
  rw [Real.sqrt_sq_eq_abs, abs_of_pos hspos] at hgb
  have hk : Continuous (fun z : Vec n => fderiv ℝ (heatKernel (s ^ 2)) z) :=
    (potential_kernel_contDiff n (s ^ 2)).continuous_fderiv (by norm_num)
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    (hk.clm_apply continuous_const).smul ((hF i).comp (continuous_const.sub continuous_id))
  have heq : (∑ i : Fin n, ∫ z : Vec n,
        fderiv ℝ (heatKernel (s ^ 2)) (p - z) (e i) • F i z) = ∫ z : Vec n, g z := by
    have hi (i : Fin n) : Integrable (fun z : Vec n =>
        fderiv ℝ (heatKernel (s ^ 2)) (p - z) (e i) • F i z) := by
      obtain ⟨hki, hint, _⟩ := potential_fixed_time_profiles (pow_pos hspos 2) (e i) 0
      exact potential_integrable_convolution_slice _ hki.continuous hint
        (F i) (hF i) B (hB i) p
    rw [← integral_finsetSum Finset.univ (fun i _ => hi i),
      ← potential_integral_translate p g hg]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      simp only [g, show p - (p - z) = z by abel]
  have hweight : 0 ≤ 2 * s := mul_nonneg (by norm_num) hspos.le
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight]
  calc
    _ ≤ (2 * s) * (s⁻¹ * J * C) := mul_le_mul_of_nonneg_left hgb hweight
    _ = 2 * J * C := by field_simp [hspos.ne']

/-- The increment of the square-time divergence potential is the segment
integral of its time-integrated directional derivative. -/
theorem heatDivergence_squareTime_potential_sub_eq_gradient_segment
    {n m : ℕ} (_hn : 1 ≤ n)
    (α K B : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1)
    (F : Fin n → Vec n → Vec m) (hF : ∀ i, HolderWith K α (F i))
    (hB : ∀ i z, ‖F i z‖ ≤ (B : ℝ)) (x h : Vec n) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let P (p : Vec n) :=
      ∫ s in Ioc (0 : ℝ) 1, (2 * s) • ∑ i : Fin n, ∫ z : Vec n,
        fderiv ℝ (heatKernel (s ^ 2)) (p - z) (e i) • F i z
    let D (p v : Vec n) :=
      ∫ s in Ioc (0 : ℝ) 1, (2 * s) • ∑ i : Fin n, ∫ z : Vec n,
        fderiv ℝ (fun w : Vec n => fderiv ℝ (heatKernel (s ^ 2)) w (e i))
          (p - z) v • F i z
    P (x + h) - P x = ∫ r in Ioc (0 : ℝ) 1, D (x + r • h) h := by
  intro e P D
  let μ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  letI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  let V (p : Vec n) (s : ℝ) := (2 * s) • ∑ i : Fin n, ∫ z : Vec n,
    fderiv ℝ (heatKernel (s ^ 2)) (p - z) (e i) • F i z
  let G (i : Fin n) (s r : ℝ) := (2 * s) • ∫ z : Vec n,
    fderiv ℝ (fun w : Vec n => fderiv ℝ (heatKernel (s ^ 2)) w (e i))
      (x + r • h - z) h • F i z
  have hcont (i : Fin n) : Continuous (F i) := (hF i).continuous hα
  have he (i : Fin n) : ‖e i‖ ≤ 1 := (e.orthonormal.norm_eq_one i).le
  have hV (p : Vec n) : Integrable (V p) μ :=
    potential_integrable_value (fun i => e i) he F hcont B hB p
  have hG (i : Fin n) : Integrable (fun q : ℝ × ℝ => G i q.1 q.2) (μ.prod μ) := by
    simpa only [G, potential_heat_hessian_apply] using
      (integrable_and_swap_heatDivergence_squareTime_hessian_segment
        α K B hα hα₁ (F i) (hF i) (hB i) x h (e i)).1
  have hsum : Integrable (fun q : ℝ × ℝ => ∑ i : Fin n, G i q.1 q.2) (μ.prod μ) :=
    integrable_finsetSum _ fun i _ => hG i
  have hslices : ∀ᵐ s ∂μ, ∀ i : Fin n, Integrable (G i s) μ := by
    apply ae_all_iff.2
    intro i
    exact ((integrable_prod_iff (hG i).aestronglyMeasurable).1 (hG i)).1
  have hstep : ∀ᵐ s ∂μ,
      V (x + h) s - V x s = ∫ r, (∑ i : Fin n, G i s r) ∂μ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioo (0 : ℝ) 1) measurableSet_Ioo, hslices] with s hs hi
    rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
    dsimp only [V]
    rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hcomponent :=
      potential_fixed_time_segment (pow_pos hs.1 2) (F i) (hcont i) B (hB i) x h (e i)
    simpa only [G, integral_smul] using
      congrArg (fun v : Vec m => (2 * s) • v) hcomponent
  have hP (p : Vec n) : P p = ∫ s, V p s ∂μ := by
    change (∫ s in Ioc (0 : ℝ) 1, V p s) = _
    rw [← potential_segment_restrict]
  have hD (r : ℝ) : D (x + r • h) h = ∫ s, (∑ i : Fin n, G i s r) ∂μ := by
    dsimp only [D, G, μ]
    rw [← potential_segment_restrict]
    simp only [Finset.smul_sum]
  simp_rw [hP, hD]
  rw [← potential_segment_restrict]
  calc
    _ = ∫ s, (V (x + h) s - V x s) ∂μ := (integral_sub (hV (x + h)) (hV x)).symm
    _ = ∫ s, (∫ r, (∑ i : Fin n, G i s r) ∂μ) ∂μ := integral_congr_ae hstep
    _ = _ := integral_integral_swap (f := fun s r => ∑ i : Fin n, G i s r) hsum

end Schauder
