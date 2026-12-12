import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffDirectionalIncrement
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffLongTimeAssembly

namespace Schauder

open MeasureTheory

/-- The square-time directional gradient increment on the long strip is
integrable, with its norm integral controlled by the unit-time Hessian moment. -/
theorem integrableOn_and_integral_norm_heatGradient_cutoffSource_longDifference_of_kernel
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
          (1 - α) * ‖x - y‖ ^ α := by
  let J : ℝ := ∫ w : Vec n,
    ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) w (‖x - y‖⁻¹ • (x - y)) d‖
  have hJ : 0 ≤ J := integral_nonneg fun w => norm_nonneg _
  have hC : 0 ≤ 2 * M * J := mul_nonneg (mul_nonneg (by norm_num) hM₀) hJ
  refine integrableOn_and_integral_norm_heatGradient_cutoffSource_squareTime_longDifference
    hxy hxy1 hα hα1 hC hW ?_
  intro s hs
  have hs₀ : 0 < s := hxy.trans hs.1
  have hweight : 0 ≤ 2 * s := mul_nonneg (by norm_num) hs₀.le
  have hkernel :=
    norm_heatGradient_cutoffSource_sub_le_normalizedHessianMoment
      hS hM hM₀ (sq_pos_of_pos hs₀) x y d
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hweight]
  calc
    _ ≤ (2 * s) * ((M * ‖x - y‖ / s ^ 2) * J) :=
      mul_le_mul_of_nonneg_left hkernel hweight
    _ = (2 * M * J) * (‖x - y‖ / s) := by
      field_simp [hs₀.ne'] <;> ring

end Schauder
