import Schauder.Analyticity.Deduction.CauchyMajorization.OrderedCompositionSumEquivalence
import Schauder.Analyticity.Deduction.CauchyMajorization.OrderedPartitionCompositionWeights
import Schauder.Analyticity.Foundations.SharedAnalysis.SmoothCompositionRemainder

/-! # The ordered-composition norm bound for the localized factorial argument -/

namespace Schauder.Analyticity

open scoped BigOperators ContDiff

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- After dividing by the total factorial, the smooth composition remainder
is bounded by the ordered-composition sum used by the scalar recurrence.
Only the nonlinear outer coefficients enter this estimate. -/
theorem norm_iteratedFDeriv_comp_sub_linear_div_factorial_le
    {f : E → F} {g : F → G} {x : E} {m : ℕ} (hm : 0 < m)
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g (f x))
    (a b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hInner : ∀ i ≤ m, 0 < i → ‖iteratedFDeriv ℝ i f x‖ ≤ (i.factorial : ℝ) * a i)
    (hOuter : ∀ i ≤ m, 2 ≤ i → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ (i.factorial : ℝ) * b i) :
    ‖iteratedFDeriv ℝ m (g ∘ f) x -
        (fderiv ℝ g (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ m f x)‖ /
        (m.factorial : ℝ) ≤
      ∑ ν ∈ Finset.range (m - 1), b (ν + 2) * orderedCompositionSum a (ν + 2) m := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos)).2
  have h := norm_iteratedFDeriv_comp_sub_linear_le_orderedPartitions hm hf hg a b hb hInner hOuter
  rw [← sum_composition_two_le_eq_orderedCompositionSum, mul_comm _ (m.factorial : ℝ),
    ← sum_orderedFinpartition_factorial_two_le_eq_sum_composition]
  simpa only [Finset.sum_filter, mul_ite, ite_mul, mul_zero, zero_mul] using h

end Schauder.Analyticity
