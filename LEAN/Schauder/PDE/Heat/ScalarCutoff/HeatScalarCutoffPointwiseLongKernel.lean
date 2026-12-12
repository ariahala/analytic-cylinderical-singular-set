import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffDirectionalIncrement
import Schauder.PDE.Heat.Kernel.HeatDirectionalHessianZeroMomentScaling
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffSquareTimeKernelBound
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffLongTimeKernelConsumer

namespace Schauder

open MeasureTheory

/-- The square-time weighted directional heat-gradient increment is bounded
pointwise by the normalized unit-time Hessian moment. -/
theorem norm_heatGradient_cutoffSource_squareTime_sub_le_scaledUnitMoment
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V] {S : Vec n → V} {M : ℝ}
    (hS : AEStronglyMeasurable S volume) (hM : ∀ᵐ z ∂volume, ‖S z‖ ≤ M)
    (hM₀ : 0 ≤ M) {s : ℝ} (hs : 0 < s) (x y h : Vec n) :
    ‖(2 * s) •
      ((∫ z, fderiv ℝ (heatKernel (s ^ 2)) (x - z) h • S z) -
        (∫ z, fderiv ℝ (heatKernel (s ^ 2)) (y - z) h • S z))‖ ≤
      (2 * M * ‖x - y‖ / s) * (∫ w : Vec n,
        ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) w (‖x - y‖⁻¹ • (x - y)) h‖) := by
  let J : ℝ := ∫ w : Vec n,
    ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) w (‖x - y‖⁻¹ • (x - y)) h‖
  change _ ≤ (2 * M * ‖x - y‖ / s) * J
  calc
    _ ≤ 2 * (M * J) * ‖x - y‖ / s :=
      norm_heatScalarCutoff_squareTime_gradient_increment_le_kernel hS hM hM₀ hs y x h
    _ = (2 * M * ‖x - y‖ / s) * J := by
      simp only [div_eq_mul_inv]
      ring

end Schauder
