import Schauder.Geometry.Sphere.Polynomials.HmScalarHarmonicTraceEigenvalue

namespace Schauder

open scoped BigOperators
open MvPolynomial

private theorem hm_pderiv_product (a : Fin 3) (p q : MvPolynomial (Fin 3) ℝ) :
    pderiv a (p * q) = pderiv a p * q + p * pderiv a q := by
  simpa only [smul_eq_mul, mul_comm, add_comm] using (pderiv a).leibniz p q

private theorem hm_pderiv_coordinate (a i : Fin 3) :
    pderiv a (X i : MvPolynomial (Fin 3) ℝ) = if a = i then 1 else 0 := by
  first
  | exact pderiv_X a i
  | by_cases h : a = i
    · subst i
      simp [pderiv_X]
    · simp [pderiv_X, h, Ne.symm h]

private theorem hm_pderiv_twice_coordinate (a b i : Fin 3) :
    pderiv a (pderiv b (X i : MvPolynomial (Fin 3) ℝ)) = 0 := by
  rw [hm_pderiv_coordinate]
  split <;> simp

private theorem hm_pderiv_commute (a b : Fin 3) (p : MvPolynomial (Fin 3) ℝ) :
    pderiv a (pderiv b p) = pderiv b (pderiv a p) := by
  induction p using MvPolynomial.induction_on
  next c =>
    simp only [pderiv_C, map_zero]
  next p q hp hq =>
    simp only [map_add, hp, hq]
  next p i hp =>
    simp only [hm_pderiv_product, map_add, hm_pderiv_twice_coordinate,
      mul_zero, zero_mul, add_zero, zero_add, hp]
    ring

private theorem hm_laplacian_coordinate_mul (i : Fin 3) (p : MvPolynomial (Fin 3) ℝ) :
    (∑ a : Fin 3, pderiv a (pderiv a (X i * p))) =
      X i * (∑ a : Fin 3, pderiv a (pderiv a p)) + 2 * pderiv i p := by
  have hterm (a : Fin 3) :
      pderiv a (pderiv a (X i * p)) =
        X i * pderiv a (pderiv a p) + (if a = i then 2 * pderiv i p else 0) := by
    simp only [hm_pderiv_product, map_add, hm_pderiv_twice_coordinate,
      zero_mul, zero_add]
    by_cases h : a = i
    · subst a
      simp only [hm_pderiv_coordinate, eq_self, if_true, one_mul]
      ring
    · simp only [hm_pderiv_coordinate, if_neg h, zero_mul, zero_add, add_zero]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

theorem hm_polynomial_angularMomentum_commutes_laplacian
    (i j : Fin 3) (p : MvPolynomial (Fin 3) ℝ) :
    (∑ a : Fin 3, MvPolynomial.pderiv a (MvPolynomial.pderiv a
      (MvPolynomial.X i * MvPolynomial.pderiv j p -
        MvPolynomial.X j * MvPolynomial.pderiv i p))) =
      MvPolynomial.X i * MvPolynomial.pderiv j
        (∑ a : Fin 3, MvPolynomial.pderiv a (MvPolynomial.pderiv a p)) -
      MvPolynomial.X j * MvPolynomial.pderiv i
        (∑ a : Fin 3, MvPolynomial.pderiv a (MvPolynomial.pderiv a p)) := by
  have hsum (b : Fin 3) (f : Fin 3 → MvPolynomial (Fin 3) ℝ) :
      pderiv b (∑ a : Fin 3, f a) = ∑ a : Fin 3, pderiv b (f a) :=
    map_sum (pderiv b).toLinearMap f Finset.univ
  have hcomm (a b : Fin 3) :
      pderiv a (pderiv a (pderiv b p)) = pderiv b (pderiv a (pderiv a p)) := calc
    _ = pderiv a (pderiv b (pderiv a p)) :=
      congrArg (fun q => pderiv a q) (hm_pderiv_commute a b p)
    _ = _ := hm_pderiv_commute a b (pderiv a p)
  simp only [map_sub, Finset.sum_sub_distrib, hm_laplacian_coordinate_mul, hsum, hcomm]
  rw [hm_pderiv_commute i j p]
  ring

end Schauder
