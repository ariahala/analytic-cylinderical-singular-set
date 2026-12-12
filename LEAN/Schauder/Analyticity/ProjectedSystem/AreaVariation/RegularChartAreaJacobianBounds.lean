import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAreaDistortion
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartLinearJacobian

/-! # Frozen Jacobian estimates for a regular Euclidean chart -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {N D : ℕ}

/-- Uniform comparison on every subset of a source ball with the Jacobian
at its center, expressed using the square root of the Gram determinant. -/
theorem exists_ball_hausdorffArea_image_jacobian_bounds (f : Vec N → Vec D) {p : Vec N}
    (hf : ContDiffAt ℝ 1 f p) (hi : Function.Injective (fderiv ℝ f p))
    (L : ℝ≥0) (hL : 1 < L) :
    ∃ r > 0, ∀ S ⊆ ball p r,
      hausdorffArea N (f '' S) ≤ (L : ℝ≥0∞)^N *
        (ENNReal.ofReal (regularChartJacobian (fderiv ℝ f p)) * volume S) ∧
      ENNReal.ofReal (regularChartJacobian (fderiv ℝ f p)) * volume S ≤
        (L : ℝ≥0∞)^N * hausdorffArea N (f '' S) := by
  simpa only [hausdorffArea_image_continuousLinearMap] using
    exists_ball_hausdorffArea_image_comparison f hf hi L hL

/-- The same estimates with the norm determinant of the frozen differential. -/
theorem exists_ball_hausdorffArea_image_bounds (f : Vec N → Vec D) {p : Vec N}
    (hf : ContDiffAt ℝ 1 f p) (hi : Function.Injective (fderiv ℝ f p))
    (L : ℝ≥0) (hL : 1 < L) :
    ∃ r > 0, ∀ S ⊆ ball p r,
      hausdorffArea N (f '' S) ≤ (L : ℝ≥0∞)^N *
        (ENNReal.ofReal (fderiv ℝ f p).toLinearMap.normDet * volume S) ∧
      ENNReal.ofReal (fderiv ℝ f p).toLinearMap.normDet * volume S ≤
        (L : ℝ≥0∞)^N * hausdorffArea N (f '' S) := by
  simpa only [regularChartJacobian_eq_normDet] using
    exists_ball_hausdorffArea_image_jacobian_bounds f hf hi L hL

end Schauder.Analyticity
