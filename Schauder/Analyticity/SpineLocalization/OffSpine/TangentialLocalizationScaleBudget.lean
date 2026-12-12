import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationRemainderNorms

/-!
# Cancellation of the off-spine scale factors
-/

namespace Schauder.Analyticity

open Set
open scoped ENNReal NNReal

/-- The scale of a value-and-increment bound on a localization patch. -/
noncomputable def localizationPatchBudget (α δ F M : ℝ≥0) : ℝ≥0 :=
  δ ^ (α : ℝ) * (F + δ⁻¹ * M)

theorem localizationPatchBudget_source_le (α δ F M : ℝ≥0) :
    F * δ ^ (α : ℝ) ≤ localizationPatchBudget α δ F M := by
  rw [localizationPatchBudget, mul_comm F]
  exact mul_le_mul_of_nonneg_left (show F ≤ F + δ⁻¹ * M from le_self_add) zero_le

/-- The square loss from the spectral and degree-one interior bounds
cancels both inverse powers of the radius in the even-kernel estimate. -/
theorem localization_square_anchor_cancel (α : ℝ≥0) {δ r : ℝ≥0}
    (hδ : 0 < δ) (hr : 0 < r) (M : ℝ≥0) :
    (((δ / 16 / r) ^ 2)⁻¹) * (4 * M * δ ^ (1 + (α : ℝ)) / r ^ 2) =
      1024 * (δ ^ (α : ℝ) * (δ⁻¹ * M)) := by
  rw [NNReal.rpow_add hδ.ne' 1 (α : ℝ), NNReal.rpow_one]
  apply NNReal.eq
  push_cast
  have hd : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hd, hr']
  <;> ring

/-- The translation estimate has one radial factor in its value cost. -/
theorem localization_translation_anchor_cancel (α : ℝ≥0) {δ r : ℝ≥0}
    (hδ : 0 < δ) (hr : 0 < r) (M : ℝ≥0) :
    (r / (δ / 16) ^ 2) * (2 * M * δ ^ (1 + (α : ℝ)) / r) =
      512 * (δ ^ (α : ℝ) * (δ⁻¹ * M)) := by
  rw [NNReal.rpow_add hδ.ne' 1 (α : ℝ), NNReal.rpow_one]
  apply NNReal.eq
  push_cast
  have hd : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hd, hr']
  <;> ring

theorem localization_near_anchor_budget (α : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ)
    (F M : ℝ≥0) :
    F * δ ^ (α : ℝ) + (δ / 2)⁻¹ * (M * δ ^ (α : ℝ)) ≤
      2 * localizationPatchBudget α δ F M := by
  have h : (δ / 2)⁻¹ * (M * δ ^ (α : ℝ)) =
      2 * (δ ^ (α : ℝ) * (δ⁻¹ * M)) := by
    rw [inv_div]
    ring
  rw [h, localizationPatchBudget, mul_add, mul_add, mul_comm F]
  exact add_le_add (le_mul_of_one_le_left (by positivity) (by norm_num)) le_rfl

theorem norm_le_cylSupOn_of_bound {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {D : Set (Point n)} {u : Point n → E} {B : ℝ≥0}
    (h : ∀ p ∈ D, ‖u p‖ ≤ (B : ℝ)) : cylSupOn D u ≤ (B : ℝ≥0∞) := by
  refine iSup_le fun p => ?_
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (h p p.property)

end Schauder.Analyticity
