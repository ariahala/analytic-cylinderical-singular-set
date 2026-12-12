import Schauder.Estimates.Translation.Trace.GradientSpineTrace

namespace Schauder

open scoped ENNReal NNReal

/-- Pointwise size and increment bounds give a bound in the cylinder Hölder norm. -/
theorem cylHolder_le_of_pointwise {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) (R : ℝ) (u : Point n → E) (A B : ℝ≥0)
    (hA : ∀ p ∈ cylinder n R, ‖u p‖ ≤ (A : ℝ))
    (hB : ∀ p ∈ cylinder n R, ∀ q ∈ cylinder n R,
      ‖u p - u q‖ ≤ (B : ℝ) * (jointDist p q) ^ (α : ℝ)) :
    cylHolder α R u ≤ ((A + B : ℝ≥0) : ℝ≥0∞) := by
  have hsup : cylSup R u ≤ (A : ℝ≥0∞) := by
    refine iSup_le fun p => ?_
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (ENNReal.ofReal_le_ofReal (hA p p.property))
  unfold cylHolder
  rw [ENNReal.coe_add]
  apply add_le_add hsup
  refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
  have hne : (p : Point n) ≠ (q : Point n) := fun h => hpq (Subtype.ext h)
  have hdist : 0 < jointDist p.val q.val := by
    unfold jointDist
    by_cases hrad : p.val.1 = q.val.1
    · have htan : p.val.2 ≠ q.val.2 := fun h => hne (Prod.ext hrad h)
      exact add_pos_of_nonneg_of_pos (abs_nonneg _)
        (norm_pos_iff.mpr (sub_ne_zero.mpr htan))
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr hrad))
        (norm_nonneg _)
  have hpow : 0 < (jointDist p.val q.val) ^ (α : ℝ) := Real.rpow_pos_of_pos hdist _
  have hratio : ‖u p - u q‖ / (jointDist p.val q.val) ^ (α : ℝ) ≤ (B : ℝ) :=
    (div_le_iff₀ hpow).2 (hB p p.property q q.property)
  simpa only [ENNReal.ofReal_coe_nnreal] using (ENNReal.ofReal_le_ofReal hratio)

end Schauder
