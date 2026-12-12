import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffLongTimeKernelConsumer
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffSquareTimeKernelBound
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffPointwiseLongKernel

namespace Schauder

open MeasureTheory

/-- For an essentially bounded source, the long-strip directional heat-gradient
increment is integrable and controlled by the unit-time Hessian moment. -/
theorem integrableOn_and_integral_norm_heatGradient_cutoffSource_longDifference_of_boundedSource
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V] {S : Vec n → V} {M α : ℝ}
    (hS : AEStronglyMeasurable S volume) (hM : ∀ᵐ z ∂volume, ‖S z‖ ≤ M)
    (hM₀ : 0 ≤ M) (x y d : Vec n)
    (hxy : 0 < ‖x - y‖) (hxy1 : ‖x - y‖ ≤ 1) (hα : 0 < α) (hα1 : α < 1)
    (hW : AEStronglyMeasurable
      (fun s : ℝ => (2 * s) •
        ((∫ z, fderiv ℝ (heatKernel (s ^ 2)) (x - z) d • S z) -
          (∫ z, fderiv ℝ (heatKernel (s ^ 2)) (y - z) d • S z)))
      (volume.restrict (Set.Ioc ‖x - y‖ 1))) :
    IntegrableOn
      (fun s : ℝ => (2 * s) •
        ((∫ z, fderiv ℝ (heatKernel (s ^ 2)) (x - z) d • S z) -
          (∫ z, fderiv ℝ (heatKernel (s ^ 2)) (y - z) d • S z)))
      (Set.Ioc ‖x - y‖ 1) ∧
      (∫ s in Set.Ioc ‖x - y‖ 1,
        ‖(2 * s) •
          ((∫ z, fderiv ℝ (heatKernel (s ^ 2)) (x - z) d • S z) -
            (∫ z, fderiv ℝ (heatKernel (s ^ 2)) (y - z) d • S z))‖) ≤
        (2 * M * (∫ w : Vec n,
          ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) w (‖x - y‖⁻¹ • (x - y)) d‖)) /
          (1 - α) * ‖x - y‖ ^ α :=
  integrableOn_and_integral_norm_heatGradient_cutoffSource_longDifference_of_kernel
    hS hM hM₀ x y d hxy hxy1 hα hα1 hW

end Schauder
