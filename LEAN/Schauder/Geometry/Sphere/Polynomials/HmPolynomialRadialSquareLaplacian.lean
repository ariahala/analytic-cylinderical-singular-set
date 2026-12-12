import Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumHomogeneous
import Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumLaplacian

namespace Schauder

open scoped BigOperators
open MvPolynomial

noncomputable section

private theorem hm_radial_pderiv_product (i : Fin 3)
    (P Q : MvPolynomial (Fin 3) ℝ) :
    pderiv i (P * Q) = pderiv i P * Q + P * pderiv i Q := by
  simpa only [smul_eq_mul, mul_comm, add_comm] using (pderiv i).leibniz P Q

private theorem hm_radial_pderiv_coordinate (i a : Fin 3) :
    pderiv i (X a : MvPolynomial (Fin 3) ℝ) = if i = a then 1 else 0 := by
  first
  | exact pderiv_X i a
  | by_cases h : i = a
    · subst a
      simp [pderiv_X]
    · simp [pderiv_X, h, Ne.symm h]

private theorem hm_radial_coeff_add (e : Fin 3 →₀ ℕ)
    (P Q : MvPolynomial (Fin 3) ℝ) :
    (P + Q).coeff e = P.coeff e + Q.coeff e := by
  rfl

private theorem hm_radial_coeff_X_pderiv (i : Fin 3)
    (e : Fin 3 →₀ ℕ) (P : MvPolynomial (Fin 3) ℝ) :
    (X i * pderiv i P).coeff e = (e i : ℝ) * P.coeff e := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
      have hmono : X i * pderiv i (monomial m c) =
          monomial m ((m i : ℝ) * c) := by
        by_cases hi : m i = 0
        · simp [pderiv_monomial, hi]
        · have hle : Finsupp.single i 1 ≤ m := by
            intro j
            by_cases hj : j = i
            · subst j
              simpa only [Finsupp.single_eq_same] using (show 1 ≤ m i by omega)
            · simp [Finsupp.single_apply, hj, Ne.symm hj]
          have hrestore : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
            rw [add_comm, tsub_add_cancel_of_le hle]
          have hX : (X i : MvPolynomial (Fin 3) ℝ) =
              monomial (Finsupp.single i 1) 1 := rfl
          simp only [pderiv_monomial, hX, monomial_mul, hrestore, one_mul] <;>
            simp [nsmul_eq_mul, mul_comm]
      rw [hmono]
      by_cases h : m = e
      · subst e
        simp [MvPolynomial.monomial]
      · simp [MvPolynomial.monomial, h, Ne.symm h]
  | add P Q hP hQ =>
      simp only [map_add, mul_add, hm_radial_coeff_add, hP, hQ]

private theorem hm_radial_euler {d : ℕ} (H : MvPolynomial (Fin 3) ℝ)
    (hH : H.IsHomogeneous d) :
    (∑ i : Fin 3, X i * pderiv i H) = C (d : ℝ) * H := by
  classical
  ext e : 1
  have hcoeff (s : Finset (Fin 3)) :
      (∑ i ∈ s, X i * pderiv i H).coeff e =
        ∑ i ∈ s, (X i * pderiv i H).coeff e := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi, hm_radial_coeff_add, ih]
  rw [hcoeff, coeff_C_mul]
  simp_rw [hm_radial_coeff_X_pderiv]
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  by_cases he : H.coeff e = 0
  · simp only [he, mul_zero]
  · have hweight : Finsupp.weight (1 : Fin 3 → ℕ) e =
        e.sum (fun _ k => k) := by
      first
      | simp [Finsupp.weight_apply, nsmul_eq_mul]
      | simp [Finsupp.weight, nsmul_eq_mul]
      | change e.sum (fun i k => k • (1 : Fin 3 → ℕ) i) = _
        simp only [Pi.one_apply, nsmul_eq_mul, mul_one]
    have hsupport : e.sum (fun _ k => k) = ∑ i : Fin 3, e i := by
      change (∑ i ∈ e.support, e i) = _
      apply Finset.sum_subset (Finset.subset_univ e.support)
      intro i _ hi
      by_contra hne
      exact hi (Finsupp.mem_support_iff.mpr hne)
    have hdegree : (∑ i : Fin 3, e i) = d :=
      hsupport.symm.trans (hweight.symm.trans (hH he))
    rw [hdegree]

/-- In three variables, multiplying a degree-`d` homogeneous polynomial by the radial square adds the Laplacian term `(4d + 6) H`. -/
theorem hm_laplacian_radial_sq_mul_of_isHomogeneous
    {d : ℕ} (H : MvPolynomial (Fin 3) ℝ) (hH : H.IsHomogeneous d) :
    let R : MvPolynomial (Fin 3) ℝ := ∑ a : Fin 3, MvPolynomial.X a ^ 2
    (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i (R * H))) =
      R * (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i H)) +
        MvPolynomial.C (4 * (d : ℝ) + 6) * H := by
  intro R
  have hsquare (i a : Fin 3) :
      pderiv i ((X a : MvPolynomial (Fin 3) ℝ) ^ 2) =
        if a = i then 2 * X i else 0 := by
    rw [pow_two, hm_radial_pderiv_product]
    by_cases h : a = i
    · subst a
      simp only [hm_radial_pderiv_coordinate, eq_self, if_true, one_mul, mul_one]
      ring
    · simp only [hm_radial_pderiv_coordinate, if_neg h, if_neg (Ne.symm h),
        zero_mul, mul_zero, add_zero]
  have hfirst (i : Fin 3) : pderiv i R = 2 * X i := by
    have hsum (f : Fin 3 → MvPolynomial (Fin 3) ℝ) :
        pderiv i (∑ a : Fin 3, f a) = ∑ a : Fin 3, pderiv i (f a) :=
      map_sum (pderiv i).toLinearMap f Finset.univ
    change pderiv i (∑ a : Fin 3, X a ^ 2) = 2 * X i
    rw [hsum]
    simp_rw [hsquare i]
    simp
  have hsecond (i : Fin 3) : pderiv i (pderiv i R) = 2 := by
    have htwo : pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 := by
      rw [show (2 : MvPolynomial (Fin 3) ℝ) = 1 + 1 by norm_num, map_add]
      simp
    rw [hfirst, hm_radial_pderiv_product, htwo, hm_radial_pderiv_coordinate]
    simp only [eq_self, if_true, zero_mul, zero_add, mul_one]
  have hterm (i : Fin 3) :
      pderiv i (pderiv i (R * H)) =
        R * pderiv i (pderiv i H) + 4 * (X i * pderiv i H) + 2 * H := by
    rw [hm_radial_pderiv_product, map_add, hm_radial_pderiv_product,
      hm_radial_pderiv_product, hsecond i, hfirst i]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hm_radial_euler H hH]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    map_add, map_mul, map_ofNat]
  ring

end

end Schauder
