import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPatching

/-!
# Simultaneous patching for finitely many jet fields
-/

namespace Schauder.Analyticity

open Metric Set
open scoped BigOperators ENNReal NNReal

/-- Local estimates on a finite sum of jet norms give a global estimate
on the same sum, with one covering constant for each field. -/
theorem sum_cylHolder_le_of_tangentialLocalization_cover
    {n : ℕ} {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {R S : ℝ} (hRS : R < S) (hd₁ : S - R ≤ 1) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (u : ∀ i, Point n → E i) (K : ℝ≥0) :
    let d := S - R
    (∀ p ∈ cylinder n R, p.1 < d / 8 →
      (∑ i, cylScaledHolderOn α (d / 2) (spineRescale p.2 (d / 2) '' cylinder n (1 / 2)) (u i)) ≤
        ENNReal.ofReal ((K : ℝ) * d ^ (α : ℝ))) →
    (∀ p ∈ cylinder n R, d / 8 ≤ p.1 →
      (∑ i, cylScaledHolderOn α (d / 16)
        (spineBaseChart n '' ball ((spineBaseChart n).symm p) (d / 16 * (1 / 16))) (u i)) ≤
        ENNReal.ofReal ((K : ℝ) * d ^ (α : ℝ))) →
    (∑ i, cylHolder α R (u i)) ≤ ((Fintype.card ι : ℕ) : ℝ≥0∞) * 1536 * (K : ℝ≥0∞) := by
  classical
  intro d hNear hFar
  calc
    _ ≤ ∑ _ : ι, (1536 : ℝ≥0∞) * (K : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro i _
      refine cylHolder_le_of_tangentialLocalization_cover hRS hd₁ α hα (u i) K ?_ ?_
      · intro p hp hpr
        exact (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)).trans (hNear p hp hpr)
      · intro p hp hpr
        exact (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)).trans (hFar p hp hpr)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Schauder.Analyticity
