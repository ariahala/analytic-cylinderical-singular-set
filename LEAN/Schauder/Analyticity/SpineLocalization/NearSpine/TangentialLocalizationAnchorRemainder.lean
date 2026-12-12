import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionRemainder
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotHolder
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotJets

/-!
# Lower-order anchors for the near-spine remainder
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff NNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The coarse remainder bound uses the Hölder seminorm of the axial
derivative. It applies to the translation anchor even when the solution's
constant part has no uniform bound. -/
theorem norm_tangentialDiffQuot_remainder_le_dirDeriv
    (α B : ℝ≥0) {t : ℝ} (ht : t ≠ 0) (v : Vec n)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (K : Vec n → ℝ) (hK : Continuous K)
    (hNonneg : ∀ a ∈ Metric.closedBall 0 ℓ, 0 ≤ K a)
    (hMass : (∫ a in Metric.closedBall 0 ℓ, K a) = 1)
    {R S T : ℝ} (hFitK : ℓ + R ≤ S) (hFitT : ‖t • v‖ + S ≤ T)
    {u : Point n → E} (hu : ContDiffOn ℝ 1 u (cylinder n T))
    (hH : ∀ p ∈ cylinder n T, ∀ q ∈ cylinder n T,
      ‖dirDeriv (0, v) u p - dirDeriv (0, v) u q‖ ≤ (B : ℝ) * jointDist p q ^ (α : ℝ)) :
    ∀ p ∈ cylinder n R,
      ‖tangentialDiffQuot t v u p - tangentialConvolve ℓ K (tangentialDiffQuot t v u) p‖ ≤
        (B : ℝ) * ℓ ^ (α : ℝ) :=
  (tangentialConvolve_remainder_bounds α B ℓ hℓ K hK hNonneg hMass hFitK
    (contDiffOn_tangentialDiffQuot t v hFitT hu).continuousOn
    (fun _ hp _ hq => norm_sub_tangentialDiffQuot_le_dirDeriv α B ht v hFitT hu hH hp hq)).1

end Schauder.Analyticity
