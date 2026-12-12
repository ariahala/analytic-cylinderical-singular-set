import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionRemainder
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationNorms

/-!
# Scaled norm bounds for the localization remainder
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ENNReal NNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Convert bounds on values and joint increments into the physical scaled norm. -/
theorem cylScaledHolderOn_le_of_pointwise (α : ℝ≥0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {D : Set (Point n)} {u : Point n → E} {A B : ℝ}
    (hA : ∀ p ∈ D, ‖u p‖ ≤ A)
    (hB : ∀ p ∈ D, ∀ q ∈ D, ‖u p - u q‖ ≤ B * jointDist p q ^ (α : ℝ)) :
    cylScaledHolderOn α ρ D u ≤ ENNReal.ofReal A + ENNReal.ofReal (ρ ^ (α : ℝ) * B) := by
  unfold cylScaledHolderOn cylSupOn
  refine add_le_add (iSup_le fun p => ENNReal.ofReal_le_ofReal (hA p p.property)) ?_
  refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ENNReal.ofReal_le_ofReal ?_
  have hD : 0 < jointDist p.val q.val := by
    by_contra! h
    have h₁ : |p.val.1 - q.val.1| ≤ 0 := by
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
    have h₂ : ‖p.val.2 - q.val.2‖ ≤ 0 := by
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans h
    exact hpq (Subtype.ext (Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h₁ (abs_nonneg _))))
      (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h₂ (norm_nonneg _))))))
  exact mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (Real.rpow_pos_of_pos hD _)).mpr (hB p p.property q q.property))
    (Real.rpow_nonneg hρ _)

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- The source remainder has size of order `ℓ^α` and scaled increment
of order `ρ^α` on any patch within the smaller cylinder. -/
theorem cylScaledHolderOn_tangentialConvolve_remainder_le
    (α B : ℝ≥0) {ℓ ρ : ℝ} (hℓ : 0 ≤ ℓ) (hρ : 0 ≤ ρ)
    (K : Vec n → ℝ) (hK : Continuous K)
    (hNonneg : ∀ a ∈ Metric.closedBall 0 ℓ, 0 ≤ K a)
    (hMass : (∫ a in Metric.closedBall 0 ℓ, K a) = 1)
    {R S : ℝ} (hfit : ℓ + R ≤ S) {D : Set (Point n)} (hD : D ⊆ cylinder n R)
    {u : Point n → E} (hu : ContinuousOn u (cylinder n S))
    (hH : ∀ p ∈ cylinder n S, ∀ q ∈ cylinder n S,
      ‖u p - u q‖ ≤ (B : ℝ) * jointDist p q ^ (α : ℝ)) :
    cylScaledHolderOn α ρ D (u - tangentialConvolve ℓ K u) ≤
      ENNReal.ofReal ((B : ℝ) * (ℓ ^ (α : ℝ) + 2 * ρ ^ (α : ℝ))) := by
  obtain ⟨hSize, hIncr⟩ :=
    tangentialConvolve_remainder_bounds α B ℓ hℓ K hK hNonneg hMass hfit hu hH
  refine (cylScaledHolderOn_le_of_pointwise α hρ
    (fun p hp => hSize p (hD hp)) (fun p hp q hq => hIncr p (hD hp) q (hD hq))).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg B.coe_nonneg (Real.rpow_nonneg hℓ _))
    (mul_nonneg (Real.rpow_nonneg hρ _) (by positivity))]
  congr 1
  ring

end Schauder.Analyticity
