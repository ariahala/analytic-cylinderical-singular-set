import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffDirectionalIncrement
import Schauder.PDE.Heat.Kernel.HeatDirectionalHessianZeroMomentScaling
import Schauder.PDE.Heat.Convolution.HeatScalarSourceSegmentFubini
import Schauder.PDE.Heat.Divergence.HeatDivergenceShortTimeIncrement

namespace Schauder

open MeasureTheory

/-- The square-time weighted spatial increment of the directional heat-gradient
convolution is controlled by the normalized unit-time Hessian moment. -/
theorem norm_heatScalarCutoff_squareTime_gradient_increment_le_kernel
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V] {S : Vec n → V} {M : ℝ}
    (hS : AEStronglyMeasurable S volume) (hM : ∀ᵐ y ∂volume, ‖S y‖ ≤ M)
    (hM₀ : 0 ≤ M) {s : ℝ} (hs : 0 < s) (p q e : Vec n) :
    let G (t : ℝ) (a : Vec n) : V :=
      ∫ y, fderiv ℝ (heatKernel t) (a - y) e • S y
    let δ := q - p
    let ν := ‖δ‖⁻¹ • δ
    let J := ∫ z : Vec n, ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) z ν e‖
    ‖(2 * s) • (G (s ^ 2) q - G (s ^ 2) p)‖ ≤ 2 * (M * J) * ‖δ‖ / s := by
  intro G δ ν J
  by_cases hpq : p = q
  · subst q
    simp [δ]
  have ht : 0 < s ^ 2 := pow_pos hs 2
  have hincrement :
      ‖G (s ^ 2) q - G (s ^ 2) p‖ ≤ (M * ‖δ‖ / s ^ 2) * J :=
    norm_heatGradient_cutoffSource_sub_le_normalizedHessianMoment hS hM hM₀ ht q p e
  let K : ℝ := ∫ z : Vec n, ‖fderiv ℝ (fderiv ℝ (heatKernel (s ^ 2))) z ν e‖
  have hmoment : K = (s ^ 2)⁻¹ * J :=
    integral_norm_heatKernel_directional_hessian_eq_inv_time_mul_unit ht ν e
  have hfixed : ‖G (s ^ 2) q - G (s ^ 2) p‖ ≤ (M * ‖δ‖) * K := by
    rw [hmoment]
    simpa only [div_eq_mul_inv, mul_assoc] using hincrement
  have hweight : 0 ≤ 2 * s := mul_nonneg (by norm_num) hs.le
  have harith : (2 * s) * ((M * ‖δ‖) * K) = 2 * (M * J) * ‖δ‖ / s := by
    rw [hmoment]
    field_simp [hs.ne'] <;> ring
  calc
    ‖(2 * s) • (G (s ^ 2) q - G (s ^ 2) p)‖ =
        (2 * s) * ‖G (s ^ 2) q - G (s ^ 2) p‖ := by
      rw [norm_smul, Real.norm_of_nonneg hweight]
    _ ≤ (2 * s) * ((M * ‖δ‖) * K) := mul_le_mul_of_nonneg_left hfixed hweight
    _ = 2 * (M * J) * ‖δ‖ / s := harith

end Schauder
