import Schauder.Geometry.Sphere.Polynomials.HmCoordinateHarmonicCorrection

open scoped BigOperators in
private noncomputable def MvPolynomial.laplacian
    (q : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ a : Fin 3, MvPolynomial.pderiv a (MvPolynomial.pderiv a q)

open private Schauder.hm_correction_pderiv_isHomogeneous
  from Schauder.Geometry.Sphere.Polynomials.HmCoordinateHarmonicCorrection

namespace Schauder

private theorem hm_laplacian_degreeDrop_pderiv_isHomogeneous
    {m : ℕ} (hm : 1 ≤ m) (i : Fin 3)
    (p : MvPolynomial (Fin 3) ℝ) (hp : p.IsHomogeneous m) :
    (MvPolynomial.pderiv i p).IsHomogeneous (m - 1) :=
  Schauder.hm_correction_pderiv_isHomogeneous hm i p hp

theorem hm_polynomial_laplacian_isHomogeneous
    {n : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p.IsHomogeneous (n + 2)) :
    (MvPolynomial.laplacian p).IsHomogeneous n := by
  change (∑ a : Fin 3,
    MvPolynomial.pderiv a (MvPolynomial.pderiv a p)).IsHomogeneous n
  have hterm (a : Fin 3) :
      (MvPolynomial.pderiv a (MvPolynomial.pderiv a p)).IsHomogeneous n := by
    have hfirst :
        (MvPolynomial.pderiv a p).IsHomogeneous (n + 1) := by
      have h := hm_laplacian_degreeDrop_pderiv_isHomogeneous
        (m := n + 2) (by omega) a p hp
      simpa using h
    have hsecond := hm_laplacian_degreeDrop_pderiv_isHomogeneous
      (m := n + 1) (by omega) a (MvPolynomial.pderiv a p) hfirst
    simpa using hsecond
  have hsum (s : Finset (Fin 3)) :
      (∑ a ∈ s, MvPolynomial.pderiv a (MvPolynomial.pderiv a p)).IsHomogeneous n := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty]
        intro e he
        exact (he (by simp)).elim
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hterm a).add ih
  exact hsum Finset.univ

end Schauder
