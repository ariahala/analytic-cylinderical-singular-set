import Schauder.Geometry.Sphere.Polynomials.HmScalarHarmonicTraceEigenvalue

namespace Schauder

open scoped BigOperators

/-- The shifted degree diagonal has quadratic-form lower bound four on
finite coefficient sums supported in degrees at least two. -/
theorem hm_high_degree_diagonal_bound {ι : Type*} (s : Finset ι)
    (degree : ι → ℕ) (c : ι → ℝ) (hdegree : ∀ i ∈ s, 2 ≤ degree i) :
    4 * (∑ i ∈ s, (c i) ^ 2) ≤
      ∑ i ∈ s, (((degree i : ℝ) * ((degree i : ℝ) + 1)) - 2) * (c i) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  let d : ℝ := degree i
  have hd : 2 ≤ d := by
    dsimp only [d]
    exact_mod_cast hdegree i hi
  have hfactor : d * (d + 1) - 2 - 4 = (d - 2) * (d + 3) := by ring
  have hgap : 0 ≤ d * (d + 1) - 2 - 4 := by
    rw [hfactor]
    have hd₀ : 0 ≤ d := le_trans (by norm_num) hd
    exact mul_nonneg (sub_nonneg.mpr hd) (add_nonneg hd₀ (by norm_num))
  exact mul_le_mul_of_nonneg_right (sub_nonneg.mp hgap) (sq_nonneg (c i))

end Schauder
