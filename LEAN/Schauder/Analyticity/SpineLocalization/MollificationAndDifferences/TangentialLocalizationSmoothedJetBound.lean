import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationSmoothedBound

/-!
# Bound the smoothed quotient by the original Hölder norm
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every field in the mixed jet norm can use the same uniform kernel
factor. Finiteness of its original norm provides the required continuity. -/
theorem cylHolder_tangentialConvolve_diffQuot_le_cylHolder
    (α : ℝ≥0) (hα : 0 < α) (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : ContDiff ℝ 1 K) (hKs : ∀ a ∉ Metric.closedBall (0 : Vec n) ℓ, K a = 0)
    (t : ℝ) (v : Vec n) {R S : ℝ} (hfit : ℓ + ‖t • v‖ + R ≤ S)
    {u : Point n → E} (hu : cylHolder α S u < ⊤) :
    cylHolder α R (tangentialConvolve ℓ K (tangentialDiffQuot t v u)) ≤
      (2 * ENNReal.ofReal (‖v‖ * ∫ a, ‖fderiv ℝ K a‖)) * cylHolder α S u := by
  let B := (cylHolder α S u).toNNReal
  have hsup : cylSup S u ≤ cylHolder α S u := le_self_add
  have hsupFin : cylSup S u < ⊤ := hsup.trans_lt hu
  have hA (p : Point n) (hp : p ∈ cylinder n S) : ‖u p‖ ≤ (B : ℝ) :=
    (norm_le_toReal_cylSup hsupFin hp).trans (ENNReal.toReal_mono hu.ne hsup)
  have hH (p : Point n) (hp : p ∈ cylinder n S) (q : Point n) (hq : q ∈ cylinder n S) :
      ‖u p - u q‖ ≤ (B : ℝ) * jointDist p q ^ (α : ℝ) :=
    norm_sub_le_cylHolder_mul_on hu hp hq
  have h := cylHolder_tangentialConvolve_diffQuot_le α ℓ K hK hKs t v hfit
    (uniformContinuousOn_of_cylHolder hα hu).continuousOn B B hA hH
  refine h.trans_eq ?_
  rw [ENNReal.coe_add, show (B : ℝ≥0∞) = cylHolder α S u from ENNReal.coe_toNNReal hu.ne]
  ring

end Schauder.Analyticity
