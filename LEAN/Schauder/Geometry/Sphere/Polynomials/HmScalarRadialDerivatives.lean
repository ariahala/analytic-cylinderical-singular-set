import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace Schauder

/-- The first two radial derivatives of a homogeneous polynomial at unit radius. -/
theorem homogeneous_polynomial_radial_derivatives {ι : Type*} {p : MvPolynomial ι ℝ}
    {d : ℕ} (hp : p.IsHomogeneous d) (x : ι → ℝ) :
    deriv (fun t : ℝ => MvPolynomial.eval (t • x) p) 1 =
        (d : ℝ) * MvPolynomial.eval x p ∧
    deriv (deriv (fun t : ℝ => MvPolynomial.eval (t • x) p)) 1 =
        (d : ℝ) * ((d : ℝ) - 1) * MvPolynomial.eval x p := by
  have hrad : (fun t : ℝ => MvPolynomial.eval (t • x) p) =
      fun t => t ^ d * MvPolynomial.eval x p := by
    funext t
    exact hp.eval_smul t x

  have hfirst : deriv (fun t : ℝ => MvPolynomial.eval (t • x) p) =
      fun t => (d : ℝ) * t ^ (d - 1) * MvPolynomial.eval x p := by
    rw [hrad]
    funext t
    rw [deriv_mul_const_field, deriv_pow_field]

  have hsecond : deriv (deriv (fun t : ℝ => MvPolynomial.eval (t • x) p)) 1 =
      deriv (fun t : ℝ => (d : ℝ) * t ^ (d - 1) * MvPolynomial.eval x p) 1 := by
    rw [hfirst]

  by_cases hdegree : 1 ≤ d
  · constructor
    · rw [hfirst]
      norm_num
    · rw [hsecond, deriv_mul_const_field, deriv_const_mul_field, deriv_pow_field]
      rw [Nat.cast_sub hdegree]
      simp only [Nat.cast_one, one_pow, mul_one]
  · have hd : d = 0 := by omega
    subst d
    constructor
    · rw [hfirst]
      simp
    · rw [hsecond]
      simp

end Schauder
