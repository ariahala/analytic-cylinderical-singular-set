import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

namespace Schauder

open scoped InnerProductSpace
open InnerProductSpace

/-- Gram–Schmidt on a sequence of pairwise orthogonal eigenspaces preserves
the eigenspace label of each vector. -/
theorem gramSchmidt_mem_orthogonal_submodule {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : ι → Submodule ℝ E)
    (hS : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, ⟪x, y⟫_ℝ = 0)
    (mode : ℕ → ι) (f : ℕ → E) (hf : ∀ i, f i ∈ S (mode i)) (n : ℕ) :
    gramSchmidt ℝ f n ∈ S (mode n) := by
  have hmain : ∀ n, gramSchmidt ℝ f n ∈ S (mode n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        rw [gramSchmidt_def]
        apply Submodule.sub_mem
        · exact hf n
        · apply Submodule.sum_mem
          intro i hi
          have hin : i < n := Finset.mem_Iio.mp hi
          rw [Submodule.starProjection_singleton]
          by_cases heq : mode i = mode n
          · apply Submodule.smul_mem
            simpa [heq] using ih i hin
          · have horth :
                ⟪gramSchmidt ℝ f i, f n⟫_ℝ = 0 :=
              hS (mode i) (mode n) heq (gramSchmidt ℝ f i) (ih i hin)
                (f n) (hf n)
            rw [horth]
            simp
  exact hmain n

end Schauder
