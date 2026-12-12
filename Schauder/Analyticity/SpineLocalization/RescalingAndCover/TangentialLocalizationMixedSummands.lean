import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationBlockNorms
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPatching

/-! Bounds inherited by the individual fields in the mixed cylinder norm. -/

namespace Schauder.Analyticity

open Set
open scoped ENNReal NNReal

variable {l d n s : ℕ} {Γ : Set (Vec d)}

theorem norm_sub_of_cylHolder_le {E : Type*} [NormedAddCommGroup E]
    {α B : ℝ≥0} {R : ℝ} {u : Point n → E} (h : cylHolder α R u ≤ (B : ℝ≥0∞))
    {p q : Point n} (hp : p ∈ cylinder n R) (hq : q ∈ cylinder n R) :
    ‖u p - u q‖ ≤ (B : ℝ) * jointDist p q ^ (α : ℝ) :=
  (norm_sub_le_cylHolder_mul_on (h.trans_lt ENNReal.coe_lt_top) hp hq).trans
    (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono ENNReal.coe_ne_top h)
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _))

theorem cylSup_lt_top_of_cylHolder_lt_top {E : Type*} [NormedAddCommGroup E]
    {α : ℝ≥0} {R : ℝ} {u : Point n → E} (h : cylHolder α R u < ⊤) :
    cylSup R u < ⊤ := (le_self_add : cylSup R u ≤ cylHolder α R u).trans_lt h

theorem cylHolder_fst_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (α : ℝ≥0) (R : ℝ) (u : Point n → E) (v : Point n → F) :
    cylHolder α R u ≤ cylHolder α R (fun p => WithLp.toLp 2 (u p, v p)) := by
  unfold cylHolder cylSup
  apply add_le_add
  · refine iSup_mono fun p => ENNReal.ofReal_le_ofReal ?_
    exact WithLp.norm_fst_le E (WithLp.toLp 2 (u p, v p))
  · refine iSup_mono fun p => iSup_mono fun q => iSup_mono fun _ => ENNReal.ofReal_le_ofReal ?_
    exact div_le_div_of_nonneg_right
      (WithLp.norm_fst_le E (WithLp.toLp 2 (u p, v p) - WithLp.toLp 2 (u q, v q)))
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _)

private theorem summands_le_of_sum_le {a b c d e f g h B : ℝ≥0∞}
    (hB : a + b + c + d + e + f + g + h ≤ B) :
    a ≤ B ∧ b ≤ B ∧ c ≤ B ∧ d ≤ B ∧ e ≤ B ∧ f ≤ B ∧ g ≤ B ∧ h ≤ B := by
  have h₇ := le_self_add.trans hB
  have h₆ := le_self_add.trans h₇
  have h₅ := le_self_add.trans h₆
  have h₄ := le_self_add.trans h₅
  have h₃ := le_self_add.trans h₄
  have h₂ := le_self_add.trans h₃
  exact ⟨le_self_add.trans h₂, le_add_self.trans h₂, le_add_self.trans h₃, le_add_self.trans h₄,
    le_add_self.trans h₅, le_add_self.trans h₆, le_add_self.trans h₇, le_add_self.trans hB⟩

set_option maxHeartbeats 600000 in
theorem cylMinimalXOn_summands_le (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0) (R : ℝ)
    {zH : Point n → LinkSobolev A s} {z₀ : Point n → Vec d}
    {z₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s} {B : ℝ≥0∞}
    (hB : cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H ≤ B) :
    cylHolder α R (fun p => p.1⁻¹ • zH p) ≤ B ∧
    cylHolder α R (fun p => WithLp.toLp 2 (cylGradient zH p, U p)) ≤ B ∧
    cylHolder α R (fun p => WithLp.toLp 2 (weightedHessian zH p,
      WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p)))) ≤ B ∧
    cylHolder α R (cylGradient z₀) ≤ B ∧ cylHolder α R (weightedHessian z₀) ≤ B ∧
    cylHolder α R z₁ ≤ B ∧ cylHolder α R (rCylGradient z₁) ≤ B ∧
    cylHolder α R (rSqCylHessian z₁) ≤ B := by
  simp only [cylMinimalXOn, cylScaledHolderOn_one_cylinder] at hB
  exact summands_le_of_sum_le hB

end Schauder.Analyticity
