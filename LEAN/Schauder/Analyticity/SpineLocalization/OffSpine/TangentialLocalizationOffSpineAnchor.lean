import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationAxialDerivative
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolution
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationEvenKernel

/-!
# Even-kernel anchors from weighted cylinder jets
-/

namespace Schauder.Analyticity

open MeasureTheory
open scoped ContDiff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a fixed positive-radius slice, the even-kernel remainder of the
signed quotient is controlled by the weighted Hessian increment. -/
theorem norm_tangentialRemainder_le_weightedHessian {r : ℝ} (hr : 0 < r)
    (y v : Vec n) {t ℓ α B : ℝ} (ht : t ≠ 0) (hℓ : 0 ≤ ℓ) (hα : 0 ≤ α) (hB : 0 ≤ B)
    (K : Vec n → ℝ) (hK : Continuous K) (hEven : ∀ a, K (-a) = K a)
    (hNonneg : ∀ a ∈ Metric.closedBall (0 : Vec n) ℓ, 0 ≤ K a)
    (hMass : (∫ a in Metric.closedBall (0 : Vec n) ℓ, K a) = 1)
    (u : Point n → E)
    (hu : ∀ x ∈ Metric.closedBall y (ℓ + ‖t • v‖), ContDiffAt ℝ 2 u (r, x))
    (hH : ∀ x ∈ Metric.closedBall y (ℓ + ‖t • v‖), ∀ z ∈ Metric.closedBall y (ℓ + ‖t • v‖),
      ‖weightedHessian u (r, x) - weightedHessian u (r, z)‖ ≤ B * ‖x - z‖ ^ α) :
    ‖tangentialDiffQuot t v u (r, y) - tangentialConvolve ℓ K (tangentialDiffQuot t v u) (r, y)‖ ≤
      ((n : ℝ) ^ 2 * (B / r) * ‖v‖) * ℓ ^ (1 + α) := by
  let g (x : Vec n) := u (r, x)
  let B' := (n : ℝ) ^ 2 * (B / r)
  have hg (x : Vec n) (hx : x ∈ Metric.closedBall y (ℓ + ‖t • v‖)) : ContDiffAt ℝ 2 g x := by
    have h : ContDiff ℝ 2 (fun p : Vec n => (r, p)) := by fun_prop
    exact (hu x hx).comp x h.contDiffAt
  have hD (x : Vec n) (hx : x ∈ Metric.closedBall y (ℓ + ‖t • v‖))
      (z : Vec n) (hz : z ∈ Metric.closedBall y (ℓ + ‖t • v‖)) :
      ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) z‖ ≤ B' * ‖x - z‖ ^ α := by
    calc
      _ ≤ (n : ℝ) ^ 2 * (‖weightedHessian u (r, x) - weightedHessian u (r, z)‖ / r) :=
        norm_sub_spine_slice_hessian_le hr (hu x hx) (hu z hz)
      _ ≤ (n : ℝ) ^ 2 * ((B * ‖x - z‖ ^ α) / r) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hH x hx z hz) hr.le) (sq_nonneg _)
      _ = _ := by dsimp [B']; ring
  have he := norm_sub_evenKernel_average_diffQuot_le y ht v hℓ hα
    (show 0 ≤ B' by dsimp [B']; positivity) K hK hEven hNonneg hMass g hg hD
  simpa only [tangentialConvolve, tangentialDiffQuot, spineRescale,
    g, B', one_mul, one_smul, add_assoc, add_comm, add_left_comm] using he

end Schauder.Analyticity
