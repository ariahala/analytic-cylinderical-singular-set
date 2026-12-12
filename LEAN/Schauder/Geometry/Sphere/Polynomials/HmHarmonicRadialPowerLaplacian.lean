import Schauder.Geometry.Sphere.Polynomials.HmPolynomialRadialSquareLaplacian

open scoped BigOperators in
private noncomputable def MvPolynomial.laplacian
    (q : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ a : Fin 3, MvPolynomial.pderiv a (MvPolynomial.pderiv a q)

namespace Schauder

open scoped BigOperators

/-- The Euclidean polynomial Laplacian lowers a positive radial-square
power on a homogeneous harmonic polynomial, with an explicit coefficient. -/
theorem hm_laplacian_radial_sq_pow_succ_mul_of_harmonic
    (h : MvPolynomial (Fin 3) ℝ) (d j : ℕ)
    (hh : h.IsHomogeneous d) (hLap : MvPolynomial.laplacian h = 0) :
    let ρ : MvPolynomial (Fin 3) ℝ := ∑ i : Fin 3, MvPolynomial.X i ^ 2
    MvPolynomial.laplacian (ρ ^ (j + 1) * h) =
      MvPolynomial.C (2 * ((j : ℝ) + 1) * (2 * (d : ℝ) + 2 * ((j : ℝ) + 1) + 1)) *
        (ρ ^ j * h) := by
  intro ρ
  have hX (i : Fin 3) :
      (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := by
    intro e he
    have heq : e = Finsupp.single i 1 := by
      by_contra hne
      apply he
      simp [MvPolynomial.X, Ne.symm hne]
    rw [heq]
    simp [Finsupp.weight_apply]
  have hρsum (s : Finset (Fin 3)) :
      (∑ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ^ 2).IsHomogeneous 2 := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty]
        intro e he
        exact (he (by simp)).elim
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        have hsquare :
            ((MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ^ 2).IsHomogeneous 2 := by
          rw [pow_two]
          exact (hX i).mul (hX i)
        exact hsquare.add ih
  have hρ : ρ.IsHomogeneous 2 := hρsum Finset.univ
  have hpower (m : ℕ) : ρ ^ (m + 1) * h = ρ * (ρ ^ m * h) := by
    rw [pow_succ', mul_assoc]
  have hpow (m : ℕ) : (ρ ^ m * h).IsHomogeneous (d + 2 * m) := by
    induction m with
    | zero =>
        simpa only [pow_zero, one_mul, Nat.mul_zero, Nat.add_zero] using hh
    | succ m ih =>
        rw [hpower m]
        simpa only [show 2 + (d + 2 * m) = d + 2 * (m + 1) by omega] using
          hρ.mul ih
  have hradial {n : ℕ} (q : MvPolynomial (Fin 3) ℝ) (hq : q.IsHomogeneous n) :
      MvPolynomial.laplacian (ρ * q) =
        ρ * MvPolynomial.laplacian q + MvPolynomial.C (4 * (n : ℝ) + 6) * q :=
    hm_laplacian_radial_sq_mul_of_isHomogeneous q hq
  induction j with
  | zero =>
      have hcoeff : 4 * (d : ℝ) + 6 =
          2 * (((0 : ℕ) : ℝ) + 1) *
            (2 * (d : ℝ) + 2 * (((0 : ℕ) : ℝ) + 1) + 1) := by
        push_cast
        ring
      rw [pow_zero, one_mul, pow_one, hradial h hh, hLap, mul_zero, zero_add, hcoeff]
  | succ j ih =>
      let A : ℝ := 2 * ((j : ℝ) + 1) *
        (2 * (d : ℝ) + 2 * ((j : ℝ) + 1) + 1)
      let B : ℝ := 4 * ((d + 2 * (j + 1) : ℕ) : ℝ) + 6
      let C : ℝ := 2 * (((j + 1 : ℕ) : ℝ) + 1) *
        (2 * (d : ℝ) + 2 * (((j + 1 : ℕ) : ℝ) + 1) + 1)
      have hcoeff : A + B = C := by
        dsimp [A, B, C]
        push_cast
        ring
      change MvPolynomial.laplacian (ρ ^ (j + 1) * h) =
        MvPolynomial.C A * (ρ ^ j * h) at ih
      change MvPolynomial.laplacian (ρ ^ (j + 1 + 1) * h) =
        MvPolynomial.C C * (ρ ^ (j + 1) * h)
      calc
        MvPolynomial.laplacian (ρ ^ (j + 1 + 1) * h) =
            ρ * (MvPolynomial.C A * (ρ ^ j * h)) +
              MvPolynomial.C B * (ρ ^ (j + 1) * h) := by
          rw [hpower (j + 1), hradial _ (hpow (j + 1)), ih]
        _ = MvPolynomial.C A * (ρ ^ (j + 1) * h) +
              MvPolynomial.C B * (ρ ^ (j + 1) * h) := by
          rw [hpower j, ← mul_assoc, mul_comm ρ (MvPolynomial.C A), mul_assoc]
        _ = MvPolynomial.C C * (ρ ^ (j + 1) * h) := by
          rw [← add_mul, ← map_add, hcoeff]

end Schauder
