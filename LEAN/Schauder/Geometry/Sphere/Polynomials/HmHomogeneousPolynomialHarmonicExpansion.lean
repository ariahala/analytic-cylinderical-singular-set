import Schauder.Geometry.Sphere.Polynomials.HmHarmonicRadialPowerLaplacian
import Schauder.Geometry.Sphere.Polynomials.HmPolynomialLaplacianDegreeDrop

open private MvPolynomial.laplacian from Schauder.Geometry.Sphere.Polynomials.HmHarmonicRadialPowerLaplacian

namespace Schauder

open scoped BigOperators

private noncomputable def hm_expansionLaplacianLinear :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ :=
  ∑ a : Fin 3, (MvPolynomial.pderiv a).toLinearMap.comp
    (MvPolynomial.pderiv a).toLinearMap

private theorem hm_expansionLaplacianLinear_apply (p : MvPolynomial (Fin 3) ℝ) :
    hm_expansionLaplacianLinear p = MvPolynomial.laplacian p := by
  unfold hm_expansionLaplacianLinear
  rw [LinearMap.sum_apply]
  rfl

private theorem hm_expansion_sum_isHomogeneous {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) ℝ) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).IsHomogeneous d) :
    (∑ i ∈ s, f i).IsHomogeneous d := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro _
      rw [Finset.sum_empty]
      intro e he
      exact (he (by simp)).elim
  | @insert i s hi ih =>
      intro hf
      rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem hm_expansion_laplacian_eq_zero_of_degree_lt_two
    {n : ℕ} {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous n) (hn : n < 2) :
    MvPolynomial.laplacian p = 0 := by
  classical
  change (∑ a : Fin 3, MvPolynomial.pderiv a (MvPolynomial.pderiv a p)) = 0
  apply Finset.sum_eq_zero
  intro a _
  let D : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ :=
    (MvPolynomial.pderiv a).toLinearMap
  change D (D p) = 0
  have hpSum : (∑ e ∈ p.support, MvPolynomial.monomial e (p.coeff e)) = p := by
    first
    | exact p.as_sum.symm
    | exact p.as_sum
    | apply MvPolynomial.ext
      intro e
      rw [MvPolynomial.coeff_sum]
      by_cases he : e ∈ p.support
      · rw [Finset.sum_eq_single e]
        · simp [MvPolynomial.coeff_monomial]
        · intro b _ hbe
          simp [MvPolynomial.coeff_monomial, hbe, Ne.symm hbe]
        · exact fun h => (h he).elim
      · have hz : p.coeff e = 0 := by
          by_contra h
          exact he (MvPolynomial.mem_support_iff.mpr h)
        rw [hz]
        apply Finset.sum_eq_zero
        intro b hb
        have hbe : b ≠ e := fun h => he (h ▸ hb)
        simp [MvPolynomial.coeff_monomial, hbe, Ne.symm hbe]
  calc
    D (D p) = ∑ e ∈ p.support, D (D (MvPolynomial.monomial e (p.coeff e))) := by
      rw [← map_sum, ← map_sum, hpSum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have hdegree : (∑ b ∈ e.support, e b) = n := by
        have hweight : Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) e = n := by
          first
          | exact hp e (MvPolynomial.mem_support_iff.mp he)
          | exact hp (MvPolynomial.mem_support_iff.mp he)
        simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using hweight
      have hle : e a ≤ n := by
        by_cases ha : a ∈ e.support
        · rw [← hdegree]
          exact Finset.single_le_sum (fun b _ => Nat.zero_le (e b)) ha
        · have hz : e a = 0 := by
            by_contra h
            exact ha (Finsupp.mem_support_iff.mpr h)
          simp [hz]
      change MvPolynomial.pderiv a
        (MvPolynomial.pderiv a (MvPolynomial.monomial e (p.coeff e))) = 0
      have ha : e a = 0 ∨ e a = 1 := by omega
      rcases ha with ha | ha <;>
        simp [MvPolynomial.pderiv_monomial, Finsupp.sub_apply, Finsupp.single_apply, ha]

theorem hm_homogeneous_polynomial_harmonic_expansion
    (n : ℕ) (p : MvPolynomial (Fin 3) ℝ) (hp : p.IsHomogeneous n) :
    let R : MvPolynomial (Fin 3) ℝ := ∑ a : Fin 3, MvPolynomial.X a ^ 2
    ∃ q : ℕ → MvPolynomial (Fin 3) ℝ,
      (∀ j ∈ Finset.range (n / 2 + 1),
        (q j).IsHomogeneous (n - 2 * j) ∧ MvPolynomial.laplacian (q j) = 0) ∧
      p = ∑ j ∈ Finset.range (n / 2 + 1), R ^ j * q j := by
  classical
  intro R
  have hX (a : Fin 3) :
      (MvPolynomial.X a : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := by
    intro e he
    have heq : e = Finsupp.single a 1 := by
      by_contra hne
      exact he (by simp [MvPolynomial.X, hne, Ne.symm hne])
    rw [heq]
    simp [Finsupp.weight_apply]
  have hR : R.IsHomogeneous 2 := by
    apply hm_expansion_sum_isHomogeneous Finset.univ
    intro a _
    rw [pow_two]
    exact (hX a).mul (hX a)
  have hRpow (j : ℕ) : (R ^ j).IsHomogeneous (2 * j) := by
    induction j with
    | zero =>
        rw [pow_zero, Nat.mul_zero]
        intro e he
        have heq : e = 0 := by
          by_contra hne
          exact he (by simp [MvPolynomial.coeff_one, hne, Ne.symm hne])
        subst e
        simp [Finsupp.weight_apply]
    | succ j ih =>
        rw [pow_succ, show 2 * (j + 1) = 2 * j + 2 by omega]
        exact ih.mul hR
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
      by_cases hn : n < 2
      · have hrange : n / 2 + 1 = 1 := by omega
        refine ⟨fun _ => p, ?_, ?_⟩
        · intro j hj
          rw [hrange, Finset.mem_range] at hj
          have hj0 : j = 0 := by omega
          subst j
          simpa only [Nat.mul_zero, Nat.sub_zero] using
            And.intro hp (hm_expansion_laplacian_eq_zero_of_degree_lt_two hp hn)
        · rw [hrange]
          simp
      · let k := (n - 2) / 2 + 1
        have hk : n / 2 + 1 = k + 1 := by
          dsimp [k]
          omega
        have hp' : p.IsHomogeneous (n - 2 + 2) := by
          rwa [show n - 2 + 2 = n by omega]
        have hLapDegree : (MvPolynomial.laplacian p).IsHomogeneous (n - 2) :=
          hm_polynomial_laplacian_isHomogeneous hp'
        obtain ⟨q, hq, hdecomp⟩ :=
          ih (n - 2) (by omega) (MvPolynomial.laplacian p) hLapDegree
        let m (j : ℕ) := n - 2 - 2 * j
        let c (j : ℕ) : ℝ :=
          2 * ((j : ℝ) + 1) * (2 * (m j : ℝ) + 2 * ((j : ℝ) + 1) + 1)
        have hc (j : ℕ) : 0 < c j := by
          dsimp [c]
          positivity
        let scaled (j : ℕ) : MvPolynomial (Fin 3) ℝ := (c j)⁻¹ • q j
        have hscaledDegree (j : ℕ) (hj : j ∈ Finset.range k) :
            (scaled j).IsHomogeneous (m j) := by
          intro e he
          have hqCoeff : (q j).coeff e ≠ 0 := by
            intro hz
            exact he (by simp [scaled, MvPolynomial.coeff_smul, hz])
          exact (hq j hj).1 hqCoeff
        have hscaledLap (j : ℕ) (hj : j ∈ Finset.range k) :
            MvPolynomial.laplacian (scaled j) = 0 := by
          rw [← hm_expansionLaplacianLinear_apply]
          change hm_expansionLaplacianLinear ((c j)⁻¹ • q j) = 0
          rw [map_smul, hm_expansionLaplacianLinear_apply, (hq j hj).2, smul_zero]
        let lift : MvPolynomial (Fin 3) ℝ :=
          ∑ j ∈ Finset.range k, R ^ (j + 1) * scaled j
        have hliftDegree : lift.IsHomogeneous n := by
          apply hm_expansion_sum_isHomogeneous (Finset.range k)
          intro j hj
          have hjle : 2 * (j + 1) ≤ n := by
            have hjlt := Finset.mem_range.mp hj
            dsimp [k] at hjlt
            omega
          have hdegree : 2 * (j + 1) + m j = n := by
            dsimp [m]
            omega
          rw [← hdegree]
          exact (hRpow (j + 1)).mul (hscaledDegree j hj)
        have hlapTerm (j : ℕ) (hj : j ∈ Finset.range k) :
            hm_expansionLaplacianLinear (R ^ (j + 1) * scaled j) = R ^ j * q j := by
          have hrad :
              MvPolynomial.laplacian (R ^ (j + 1) * q j) =
                MvPolynomial.C (c j) * (R ^ j * q j) :=
            hm_laplacian_radial_sq_pow_succ_mul_of_harmonic
              (q j) (m j) j (hq j hj).1 (hq j hj).2
          have hrad' :
              hm_expansionLaplacianLinear (R ^ (j + 1) * q j) =
                c j • (R ^ j * q j) := by
            rw [hm_expansionLaplacianLinear_apply, Algebra.smul_def]
            exact hrad
          have hmul : R ^ (j + 1) * scaled j =
              (c j)⁻¹ • (R ^ (j + 1) * q j) := by
            simp only [scaled, Algebra.smul_def]
            ac_rfl
          rw [hmul, map_smul, hrad', smul_smul, inv_mul_cancel₀ (ne_of_gt (hc j)), one_smul]
        have hliftLap : hm_expansionLaplacianLinear lift = MvPolynomial.laplacian p := by
          calc
            hm_expansionLaplacianLinear lift =
                ∑ j ∈ Finset.range k, hm_expansionLaplacianLinear
                  (R ^ (j + 1) * scaled j) := by
              dsimp only [lift]
              rw [map_sum]
            _ = ∑ j ∈ Finset.range k, R ^ j * q j := Finset.sum_congr rfl hlapTerm
            _ = MvPolynomial.laplacian p := hdecomp.symm
        have hremDegree : (p - lift).IsHomogeneous n := by
          intro e he
          by_cases hpe : p.coeff e = 0
          · have hLiftCoeff : lift.coeff e ≠ 0 := by
              intro hle
              exact he (by simp [MvPolynomial.coeff_sub, hpe, hle])
            exact hliftDegree hLiftCoeff
          · exact hp hpe
        have hremLap : MvPolynomial.laplacian (p - lift) = 0 := by
          rw [← hm_expansionLaplacianLinear_apply, map_sub, hliftLap,
            hm_expansionLaplacianLinear_apply, sub_self]
        let Q : ℕ → MvPolynomial (Fin 3) ℝ
          | 0 => p - lift
          | j + 1 => scaled j
        refine ⟨Q, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero =>
              simpa only [Q, Nat.mul_zero, Nat.sub_zero] using And.intro hremDegree hremLap
          | succ j =>
              have hj' : j ∈ Finset.range k := by
                rw [Finset.mem_range, hk] at hj
                exact Finset.mem_range.mpr (by omega)
              have hd : n - 2 * (j + 1) = m j := by
                dsimp [m]
                omega
              change (scaled j).IsHomogeneous (n - 2 * (j + 1)) ∧
                MvPolynomial.laplacian (scaled j) = 0
              rw [hd]
              exact ⟨hscaledDegree j hj', hscaledLap j hj'⟩
        · rw [hk, Finset.sum_range_succ']
          simp only [Q, pow_zero, one_mul]
          first
          | change p = lift + (p - lift)
            abel
          | change p = (p - lift) + lift
            abel

end Schauder
