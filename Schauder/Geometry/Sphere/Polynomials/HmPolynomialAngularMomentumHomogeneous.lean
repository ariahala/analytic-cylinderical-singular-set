import Mathlib.Algebra.MvPolynomial.Basic
import Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumLaplacian

namespace Schauder

open MvPolynomial

private theorem hm_coeff_monomial (d m : Fin 3 →₀ ℕ) (c : ℝ) :
    (monomial m c : MvPolynomial (Fin 3) ℝ).coeff d =
      if m = d then c else 0 := by
  classical
  by_cases h : m = d
  · subst m
    simp [MvPolynomial.monomial]
  · simp [MvPolynomial.monomial, h, Ne.symm h]

private theorem hm_mem_support_iff (P : MvPolynomial (Fin 3) ℝ) (d : Fin 3 →₀ ℕ) :
    d ∈ P.support ↔ P.coeff d ≠ 0 := by
  first
  | exact MvPolynomial.mem_support_iff
  | exact AddMonoidAlgebra.mem_support_iff
  | simp

private theorem hm_weight_eq_sum (d : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) d = d.sum (fun _ k => k) := by
  first
  | simp [Finsupp.weight_apply, nsmul_eq_mul]
  | simp [Finsupp.weight, nsmul_eq_mul]
  | change d.sum (fun i k => k • (1 : Fin 3 → ℕ) i) = _
    simp only [Pi.one_apply, nsmul_eq_mul, mul_one]

private theorem hm_coeff_pderiv
    (i : Fin 3) (d : Fin 3 →₀ ℕ) (P : MvPolynomial (Fin 3) ℝ) :
    (pderiv i P).coeff d =
      (d i + 1) • P.coeff (d + Finsupp.single i 1) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [pderiv_monomial, hm_coeff_monomial, hm_coeff_monomial]
    by_cases hi : m i = 0
    · have hne : m ≠ d + Finsupp.single i 1 := by
        intro hm
        have hmi : m i = d i + 1 := by
          simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using
            congrArg (fun u : Fin 3 →₀ ℕ => u i) hm
        omega
      simp [hi, hne]
    · have hle : Finsupp.single i 1 ≤ m := by
        intro j
        by_cases hj : j = i
        · subst j
          simpa only [Finsupp.single_eq_same] using
            (show 1 ≤ m i by omega)
        · simp [Finsupp.single_apply, hj, Ne.symm hj]
      have hrestore : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
        tsub_add_cancel_of_le hle
      by_cases he : m - Finsupp.single i 1 = d
      · have hm : m = d + Finsupp.single i 1 := by
          rw [← he, hrestore]
        have hmi : m i = d i + 1 := by
          simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using
            congrArg (fun u : Fin 3 →₀ ℕ => u i) hm
        simp [he, hm, hmi, nsmul_eq_mul, mul_comm]
      · have hm : m ≠ d + Finsupp.single i 1 := by
          intro hm
          exact he (add_right_cancel (hrestore.trans hm))
        simp only [if_neg he, if_neg hm, smul_zero]
  | add p q hp hq =>
    simp [map_add, hp, hq, smul_add]

private theorem hm_pderiv_degree_of_coeff_ne_zero
    {P : MvPolynomial (Fin 3) ℝ} {n : ℕ} (hP : P.IsHomogeneous n)
    (i : Fin 3) (d : Fin 3 →₀ ℕ) (hd : (pderiv i P).coeff d ≠ 0) :
    (d.sum fun _ k => k) + 1 = n := by
  have hc : P.coeff (d + Finsupp.single i 1) ≠ 0 := by
    intro hc
    apply hd
    rw [hm_coeff_pderiv, hc, smul_zero]
  have hdeg : ((d + Finsupp.single i 1).sum fun _ k => k) = n := by
    rw [← hm_weight_eq_sum]
    exact hP hc
  have hadd : ((d + Finsupp.single i 1).sum fun _ k => k) =
      (d.sum fun _ k => k) + 1 := by
    first
    | (rw [Finsupp.sum_add_index'] <;> simp [Finsupp.sum_single_index] <;> done)
    | (rw [Finsupp.sum_add_index] <;> simp [Finsupp.sum_single_index])
  exact hadd.symm.trans hdeg

/-- A coordinate angular-momentum polynomial stays in the same homogeneous degree. -/
theorem hm_polynomial_angularMomentum_isHomogeneous
    {P : MvPolynomial (Fin 3) ℝ} {n : ℕ}
    (hP : P.IsHomogeneous n) (a b : Fin 3) :
    (MvPolynomial.X a * MvPolynomial.pderiv b P -
      MvPolynomial.X b * MvPolynomial.pderiv a P).IsHomogeneous n := by
  cases n with
  | zero =>
      classical
      have hconstant : P = C (P.coeff 0) := by
        ext d : 1
        have hC : (C (P.coeff 0) : MvPolynomial (Fin 3) ℝ) = monomial 0 (P.coeff 0) := by
          rfl
        change P.coeff d = (C (P.coeff 0) : MvPolynomial (Fin 3) ℝ).coeff d
        rw [hC, hm_coeff_monomial]
        by_cases hd : 0 = d
        · subst d
          rw [if_pos rfl]
        · rw [if_neg hd]
          by_contra hc
          have hw : Finsupp.weight (1 : Fin 3 → ℕ) d = 0 :=
            hP hc
          rw [hm_weight_eq_sum] at hw
          apply hd
          symm
          apply Finsupp.ext
          intro j
          change d j = 0
          by_contra hj
          have hle : d j ≤ ∑ k ∈ d.support, d k :=
            Finset.single_le_sum (fun k _ => Nat.zero_le (d k))
              (Finsupp.mem_support_iff.mpr hj)
          change (∑ k ∈ d.support, d k) = 0 at hw
          omega
      have hzero (i : Fin 3) : pderiv i P = 0 := by
        rw [hconstant, pderiv_C]
      simp only [hzero, mul_zero, sub_zero]
      intro d hd
      exfalso
      simpa using hd
  | succ n =>
      have hderiv (i : Fin 3) : (pderiv i P).IsHomogeneous n := by
        intro d hd
        have hdeg := hm_pderiv_degree_of_coeff_ne_zero hP i d hd
        rw [hm_weight_eq_sum]
        omega
      have hcoord (i : Fin 3) : (X i : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := by
        first
        | exact isHomogeneous_X _
        | exact isHomogeneous_X _ _
      have hmul (i j : Fin 3) : (X i * pderiv j P).IsHomogeneous (n + 1) := by
        simpa only [Nat.add_comm 1 n] using (hcoord i).mul (hderiv j)
      exact (hmul a b).sub (hmul b a)

end Schauder
