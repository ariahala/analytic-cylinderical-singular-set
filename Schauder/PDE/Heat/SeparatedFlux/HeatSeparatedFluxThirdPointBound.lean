import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxHessianBound
import Schauder.PDE.Heat.Hessian.HeatHessianSegmentMomentBound
import Schauder.PDE.Heat.Kernel.HeatThirdDirectionalMomentScaling
import Schauder.PDE.Heat.Convolution.ScalarKernelReflectionTransport

namespace Schauder

open MeasureTheory
open scoped NNReal

/-- At a point separated from the flux, the integral of the norm of the third
directional derivative times the flux is bounded by its unit-time second moment. -/
theorem integrable_and_norm_heatThird_separatedFlux_at_point
    {n m : ℕ} [NeZero n] {t : ℝ} (ht : 0 < t) (x d p q : Vec n)
    {δ : ℝ} (hδ : 0 < δ) {F : Vec n → Vec m} {B : ℝ≥0}
    (hF : AEStronglyMeasurable F volume)
    (hB : ∀ᵐ y ∂volume, ‖F y‖ ≤ (B : ℝ))
    (hzero : ∀ᵐ y ∂volume.restrict {y : Vec n | ‖x - y‖ < δ}, F y = 0) :
    Integrable (fun y : Vec n =>
      (((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel t))) (x - y)) d) p q) • F y)
      volume ∧
      (∫ y : Vec n,
        ‖(((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel t))) (x - y)) d) p q) • F y‖
          ∂volume) ≤
        (B : ℝ) / δ ^ 2 * t ^ (-(1 / 2 : ℝ)) *
          (∫ z : Vec n,
            ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z) d) p q‖ *
              ‖z‖ ^ 2 ∂volume) := by
  let D (s : ℝ) (z : Vec n) : ℝ :=
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel s))) z) d) p q
  let K (s : ℝ) (z : Vec n) : ℝ := ‖D s z‖ * ‖z‖ ^ 2
  let A : ℝ := (B : ℝ) / δ ^ 2
  let G (y : Vec n) : Vec m := D t (x - y) • F y
  have hsq : ContDiff ℝ 3 (fun z : Vec n => ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
  have harg : ContDiff ℝ 3 (fun z : Vec n => -(‖z‖ ^ 2) / 4) := by
    simp only [div_eq_mul_inv]
    exact hsq.neg.mul contDiff_const
  have hgaussian : ContDiff ℝ 3 (heatGaussian : Vec n → ℝ) :=
    Real.contDiff_exp.comp harg
  have hunit : ContDiff ℝ 3 (heatKernel 1 : Vec n → ℝ) := by
    rw [show (heatKernel 1 : Vec n → ℝ) =
        (fun z => (∫ u : Vec n, heatGaussian u)⁻¹ * heatGaussian z) by
      funext z
      simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]]
    exact contDiff_const.mul hgaussian
  let L : Vec n →L[ℝ] Vec n := (Real.sqrt t)⁻¹ • ContinuousLinearMap.id ℝ (Vec n)
  have hsmooth : ContDiff ℝ 3 (heatKernel t : Vec n → ℝ) := by
    rw [show (heatKernel t : Vec n → ℝ) =
        (fun z => ((Real.sqrt t) ^ Module.finrank ℝ (Vec n))⁻¹ * heatKernel 1 (L z)) by
      funext z
      exact heatKernel_eq_inv_sqrt_pow_mul_unit ht z]
    exact contDiff_const.mul (hunit.comp L.contDiff)
  have h₁ : ContDiff ℝ 2 (fderiv ℝ (heatKernel t : Vec n → ℝ)) :=
    hsmooth.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (heatKernel t : Vec n → ℝ))) :=
    h₁.fderiv_right (by norm_num)
  have hD : Continuous (D t) :=
    (((h₂.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := d))).clm_apply
      (continuous_const (y := p))).clm_apply (continuous_const (y := q))
  have hGmeas : AEStronglyMeasurable G volume :=
    (hD.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hF
  have htwo : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hK : Integrable (K t) volume := by
    simpa only [K, D, htwo, Real.rpow_two] using
      integrable_norm_heatKernel_third_directional_mul_rpow ht 2 d p q
  have hK₀ (z : Vec n) : 0 ≤ K t z := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hKn (z : Vec n) : ‖K t z‖ = K t z := Real.norm_of_nonneg (hK₀ z)
  obtain ⟨href, href_norm⟩ :=
    integrable_reflected_scalarKernel_and_integral_norm
      (volume : Measure (Vec n)) x (K t) hK
  have htransport : (∫ y : Vec n, K t (x - y) ∂volume) = ∫ z : Vec n, K t z ∂volume := by
    simpa only [hKn] using href_norm
  have htime : (∫ z : Vec n, K t z ∂volume) =
      t ^ (-(1 / 2 : ℝ)) * (∫ z : Vec n, K 1 z ∂volume) := by
    have hexp : ((2 : ℝ) - 3) / 2 = -(1 / 2 : ℝ) := by norm_num
    simpa only [K, D, htwo, Real.rpow_two, hexp] using
      integral_norm_heatKernel_third_directional_mul_rpow_eq_scaled_unit ht 2 d p q
  have hA : 0 ≤ A := div_nonneg B.coe_nonneg (sq_nonneg δ)
  have hball : MeasurableSet {y : Vec n | ‖x - y‖ < δ} :=
    (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const).measurableSet
  have hzero' : ∀ᵐ y : Vec n ∂volume, ‖x - y‖ < δ → F y = 0 :=
    (ae_restrict_iff' hball).1 hzero
  have hbound : ∀ᵐ y : Vec n ∂volume, ‖G y‖ ≤ A * K t (x - y) := by
    filter_upwards [hB, hzero'] with y hy hzy
    change ‖D t (x - y) • F y‖ ≤ A * K t (x - y)
    by_cases hnear : ‖x - y‖ < δ
    · rw [hzy hnear, smul_zero, norm_zero]
      exact mul_nonneg hA (hK₀ _)
    · have hdist : δ ^ 2 ≤ ‖x - y‖ ^ 2 :=
        pow_le_pow_left₀ hδ.le (le_of_not_gt hnear) 2
      have hBdist : (B : ℝ) ≤ A * ‖x - y‖ ^ 2 := by
        calc
          (B : ℝ) = A * δ ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hδ.ne')).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hdist hA
      rw [norm_smul]
      calc
        ‖D t (x - y)‖ * ‖F y‖ ≤ ‖D t (x - y)‖ * (B : ℝ) :=
          mul_le_mul_of_nonneg_left hy (norm_nonneg _)
        _ ≤ ‖D t (x - y)‖ * (A * ‖x - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hBdist (norm_nonneg _)
        _ = _ := by dsimp only [K]; ring
  have hmajor : Integrable (fun y : Vec n => A * K t (x - y)) volume :=
    href.const_mul A
  have hG : Integrable G volume := hmajor.mono' hGmeas hbound
  change Integrable G volume ∧
    (∫ y : Vec n, ‖G y‖ ∂volume) ≤
      A * t ^ (-(1 / 2 : ℝ)) * (∫ z : Vec n, K 1 z ∂volume)
  refine ⟨hG, ?_⟩
  calc
    (∫ y : Vec n, ‖G y‖ ∂volume) ≤ ∫ y : Vec n, A * K t (x - y) ∂volume :=
      integral_mono_ae hG.norm hmajor hbound
    _ = _ := by rw [integral_const_mul, htransport, htime, mul_assoc]

end Schauder
