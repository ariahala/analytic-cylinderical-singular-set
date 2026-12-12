import Schauder.Geometry.Sphere.Polynomials.HmPolynomialRadialSquareLaplacian
import Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumLaplacian

open scoped BigOperators in
private noncomputable def MvPolynomial.laplacian
    (q : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ a : Fin 3, MvPolynomial.pderiv a (MvPolynomial.pderiv a q)

open private Schauder.hm_pderiv_product Schauder.hm_pderiv_commute
  Schauder.hm_laplacian_coordinate_mul from Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumLaplacian

namespace Schauder

open scoped BigOperators
open MvPolynomial

noncomputable section

local notation "laplacian" => MvPolynomial.laplacian

private theorem hm_correction_pderiv_isHomogeneous
    {m : ℕ} (hm : 1 ≤ m) (i : Fin 3)
    (p : MvPolynomial (Fin 3) ℝ) (hp : p.IsHomogeneous m) :
    (pderiv i p).IsHomogeneous (m - 1) := by
  intro e he
  have hcoeff : p.coeff (e + Finsupp.single i 1) ≠ 0 := by
    intro hz
    apply he
    have hz' : p.coeff (Finsupp.single i 1 + e) = 0 := by
      rwa [add_comm (Finsupp.single i 1) e]
    first
    | rw [coeff_pderiv] <;> simp [hz, hz']
    | rw [pderiv_coeff] <;> simp [hz, hz']
  have hdegree : Finsupp.weight (1 : Fin 3 → ℕ) (e + Finsupp.single i 1) = m :=
    hp hcoeff
  have hsingle : Finsupp.weight (1 : Fin 3 → ℕ) (Finsupp.single i 1) = 1 := by
    first
    | solve | simp [Finsupp.weight_apply]
    | solve | simp [Finsupp.weight]
  rw [map_add, hsingle] at hdegree
  change Finsupp.weight (1 : Fin 3 → ℕ) e = m - 1
  omega

/-- Multiplying a homogeneous harmonic polynomial by a coordinate produces a
harmonic term of the next degree plus a radial square times a lower-degree term. -/
theorem hm_coordinate_harmonic_correction
    {m : ℕ} (hm : 1 ≤ m) (i : Fin 3)
    (p : MvPolynomial (Fin 3) ℝ) (hp : p.IsHomogeneous m)
    (hΔ : MvPolynomial.laplacian p = 0) :
    let Q : MvPolynomial (Fin 3) ℝ := ∑ a : Fin 3, MvPolynomial.X a ^ 2
    let H := MvPolynomial.X i * p -
      MvPolynomial.C ((2 * (m : ℝ) + 1)⁻¹) * (Q * MvPolynomial.pderiv i p)
    H.IsHomogeneous (m + 1) ∧ MvPolynomial.laplacian H = 0 := by
  intro Q H
  let D := pderiv i p
  let c : ℝ := (2 * (m : ℝ) + 1)⁻¹
  change (X i * p - C c * (Q * D)).IsHomogeneous (m + 1) ∧
    laplacian (X i * p - C c * (Q * D)) = 0
  have hD : D.IsHomogeneous (m - 1) :=
    hm_correction_pderiv_isHomogeneous hm i p hp
  have hX (a : Fin 3) : (X a : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := by
    first
    | exact isHomogeneous_X ℝ a
    | exact isHomogeneous_X a
    | exact isHomogeneous_X
  have hQsum (s : Finset (Fin 3)) :
      (∑ a ∈ s, (X a : MvPolynomial (Fin 3) ℝ) ^ 2).IsHomogeneous 2 := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty]
        intro e he
        exact (he (by simp)).elim
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hsquare : ((X a : MvPolynomial (Fin 3) ℝ) ^ 2).IsHomogeneous 2 := by
          rw [pow_two]
          exact (hX a).mul (hX a)
        exact hsquare.add ih
  have hQ : Q.IsHomogeneous 2 := hQsum Finset.univ
  have hQD : (Q * D).IsHomogeneous (m + 1) := by
    simpa only [show 2 + (m - 1) = m + 1 by omega] using hQ.mul hD
  have hC : (C c : MvPolynomial (Fin 3) ℝ).IsHomogeneous 0 := by
    first
    | exact isHomogeneous_C c
    | exact isHomogeneous_C (Fin 3) c
    | exact isHomogeneous_C
  have hcoordHom : (X i * p).IsHomogeneous (m + 1) := by
    simpa only [Nat.add_comm 1 m] using (hX i).mul hp
  have hcorrectionHom : (C c * (Q * D)).IsHomogeneous (m + 1) := by
    simpa only [Nat.zero_add] using hC.mul hQD
  refine ⟨hcoordHom.sub hcorrectionHom, ?_⟩
  have htrace (q : MvPolynomial (Fin 3) ℝ) :
      laplacian q = ∑ a : Fin 3, pderiv a (pderiv a q) := rfl
  have hcoord : laplacian (X i * p) = 2 * D := by
    rw [htrace, Schauder.hm_laplacian_coordinate_mul, ← htrace, hΔ, mul_zero, zero_add]
  have hcomm (q : MvPolynomial (Fin 3) ℝ) :
      laplacian (pderiv i q) = pderiv i (laplacian q) := by
    have hsum (f : Fin 3 → MvPolynomial (Fin 3) ℝ) :
        pderiv i (∑ a : Fin 3, f a) = ∑ a : Fin 3, pderiv i (f a) :=
      map_sum (pderiv i).toLinearMap f Finset.univ
    rw [htrace (pderiv i q), htrace q, hsum]
    apply Finset.sum_congr rfl
    intro a _
    calc
      pderiv a (pderiv a (pderiv i q)) = pderiv a (pderiv i (pderiv a q)) :=
        congrArg (fun r => pderiv a r) (Schauder.hm_pderiv_commute a i q)
      _ = pderiv i (pderiv a (pderiv a q)) :=
        Schauder.hm_pderiv_commute a i (pderiv a q)
  have hDlap : laplacian D = 0 := by
    change laplacian (pderiv i p) = 0
    rw [hcomm, hΔ, map_zero]
  have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast (show m - 1 + 1 = m by omega)
  have hfactor : 4 * ((m - 1 : ℕ) : ℝ) + 6 = 4 * (m : ℝ) + 2 := by
    linarith only [hcast]
  have hradial : laplacian (Q * D) = C (4 * (m : ℝ) + 2) * D := by
    have hrad := hm_laplacian_radial_sq_mul_of_isHomogeneous D hD
    change (∑ a : Fin 3, pderiv a (pderiv a (Q * D))) =
      Q * (∑ a : Fin 3, pderiv a (pderiv a D)) +
        C (4 * ((m - 1 : ℕ) : ℝ) + 6) * D at hrad
    simpa only [← htrace, hDlap, mul_zero, zero_add, hfactor] using hrad
  have hsub (u v : MvPolynomial (Fin 3) ℝ) :
      laplacian (u - v) = laplacian u - laplacian v := by
    simp only [htrace, map_sub, Finset.sum_sub_distrib]
  have hscale (r : ℝ) (q : MvPolynomial (Fin 3) ℝ) :
      laplacian (C r * q) = C r * laplacian q := by
    simp only [htrace, Schauder.hm_pderiv_product, pderiv_C, zero_mul, zero_add,
      Finset.mul_sum]
  have hne : 2 * (m : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
  have hcancel : c * (4 * (m : ℝ) + 2) = 2 := by
    calc
      c * (4 * (m : ℝ) + 2) = c * (2 * (m : ℝ) + 1) * 2 := by ring
      _ = 2 := by
        change (2 * (m : ℝ) + 1)⁻¹ * (2 * (m : ℝ) + 1) * 2 = 2
        rw [inv_mul_cancel₀ hne, one_mul]
  rw [hsub, hscale, hcoord, hradial, ← mul_assoc, ← map_mul, hcancel]
  simp only [map_ofNat, sub_self]

end

end Schauder
