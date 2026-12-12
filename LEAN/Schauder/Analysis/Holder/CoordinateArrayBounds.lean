import Schauder.Analysis.Holder.CylinderHolderBound

namespace Schauder

open scoped BigOperators ENNReal NNReal

/-- The Euclidean norm of a finite array is at most the sum of its component norms. -/
theorem norm_piLp_two_le_sum {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] (x : PiLp 2 (fun _ : ι => E)) :
    ‖x‖ ≤ ∑ i, ‖x i‖ := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
  exact ⟨Finset.sum_nonneg (fun _ _ => norm_nonneg _),
    Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)⟩

/-- Coordinate size and increment bounds combine with their summed constants
in the cylinder Hölder norm. -/
theorem cylHolder_piLp_two_le_of_pointwise {n : ℕ} {ι E : Type*}
    [Fintype ι] [NormedAddCommGroup E]
    (α : ℝ≥0) (R : ℝ) (u : ι → Point n → E) (A B : ι → ℝ≥0)
    (hA : ∀ i p, p ∈ cylinder n R → ‖u i p‖ ≤ (A i : ℝ))
    (hB : ∀ i p, p ∈ cylinder n R → ∀ q, q ∈ cylinder n R →
      ‖u i p - u i q‖ ≤ (B i : ℝ) * jointDist p q ^ (α : ℝ)) :
    cylHolder α R (fun p => WithLp.toLp 2 (fun i => u i p)) ≤
      ((((∑ i, A i) + (∑ i, B i)) : ℝ≥0) : ℝ≥0∞) := by
  apply cylHolder_le_of_pointwise α R _ (∑ i, A i) (∑ i, B i)
  · intro p hp
    apply (norm_piLp_two_le_sum _).trans
    push_cast
    exact Finset.sum_le_sum fun i _ => hA i p hp
  · intro p hp q hq
    apply (norm_piLp_two_le_sum _).trans
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hB i p hp q hq

end Schauder
