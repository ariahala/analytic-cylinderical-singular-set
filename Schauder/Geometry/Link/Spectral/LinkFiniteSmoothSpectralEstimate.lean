import Schauder.Geometry.Link.Spectral.LinkOrderOneSpectralComparison
import Schauder.Geometry.Link.Jacobi.LinkUniformGlobalJacobiEstimate

/-! The global elliptic estimate controls finite spectral sums at every order. -/

namespace Schauder

open MeasureTheory
open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)} {I : Type*}

private theorem norm_smoothLinkSobolev_zero_finset_eigenmodes (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (F : Finset I) (c : I → ℝ)
    (U : I → SmoothNormalSection A) {b : I → LinkJetL2 A 0} (hb : Orthonormal ℝ b)
    (hU : ∀ i, (smoothLinkSobolev A hsphere 0 (U i)).val = b i) :
    ‖smoothLinkSobolev A hsphere 0 (finsetSmoothNormalSection A F c U)‖ =
      Real.sqrt (∑ i ∈ F, (c i) ^ 2) := by
  have hsq : ‖smoothLinkSobolev A hsphere 0 (finsetSmoothNormalSection A F c U)‖ ^ 2 =
      ∑ i ∈ F, (c i) ^ 2 := by
    change ‖(smoothLinkSobolev A hsphere 0 (finsetSmoothNormalSection A F c U)).val‖ ^ 2 = _
    rw [smoothLinkSobolev_zero_finset_eigenmodes A hsphere F c U b hU,
      ← real_inner_self_eq_norm_sq, hb.inner_sum]
    simp only [conj_trivial, pow_two]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- The smooth geometric norm of a finite eigenmode sum is controlled by
its weighted coefficients, with constants uniform over link atlases. -/
theorem exists_uniform_finsetSmoothEigenmodes_norm_le
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ)
    (henergy : ∀ (A : LinkAtlas l Γ) (u v : SmoothNormalSection A),
      (∀ (j : Fin A.count) (p : (A.param j).source), (v.val ((A.param j) p.val)).val =
        shift • (u.val ((A.param j) p.val)).val - linkJacobiAt A u j p) →
      linkSobolevNormSq A 1 u ≤ (∫ θ, ⟪(u.val θ).val, (v.val θ).val⟫_ℝ ∂A.riemannianVolume) ∧
      (∫ θ, ⟪(u.val θ).val, (v.val θ).val⟫_ℝ ∂A.riemannianVolume) ≤
        shift * linkSobolevNormSq A 1 u)
    (s : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : LinkAtlas l Γ) (ι : Type*) (F : Finset ι) (c μ : ι → ℝ)
      (U : ι → SmoothNormalSection A) (b : ι → LinkJetL2 A 0),
      Orthonormal ℝ b → (∀ i, 1 ≤ shift + μ i) →
      (∀ i, satisfies_link_eigen_equation A (μ i) (U i)) →
      (∀ i, (smoothLinkSobolev A hsphere 0 (U i)).val = b i) →
      ‖smoothLinkSobolev A hsphere s (finsetSmoothNormalSection A F c U)‖ ≤
        D * Real.sqrt (∑ i ∈ F, (shift + μ i) ^ s * (c i) ^ 2) := by
  induction s using Nat.twoStepInduction with
  | zero =>
    refine ⟨1, zero_le_one, fun A _ F c μ U b hb _ _ hrep => ?_⟩
    simpa only [pow_zero, one_mul] using
      (norm_smoothLinkSobolev_zero_finset_eigenmodes A hsphere F c U hb hrep).le
  | one =>
    refine ⟨1, zero_le_one, fun A _ F c μ U b hb _ hU hrep => ?_⟩
    rw [one_mul, norm_smoothLinkSobolev]
    simp only [pow_one]
    exact Real.sqrt_le_sqrt
      (link_orderOne_finset_eigenmode_normSq_comparison A hsphere shift (henergy A)
        F c μ U hU hb hrep).1
  | more m hm _ =>
    obtain ⟨D, hD, hDm⟩ := hm
    obtain ⟨C, hC, hCm⟩ := exists_uniform_global_shiftedJacobi_elliptic_estimate
      (l := l) hsphere shift m
    refine ⟨C * (D + 1), mul_nonneg hC (add_nonneg hD zero_le_one), ?_⟩
    intro A ι F c μ U b hb hμ hU hrep
    let e (i : ι) := (shift + μ i) * c i
    let u := finsetSmoothNormalSection A F c U
    let v := finsetSmoothNormalSection A F e U
    let R : ℝ := Real.sqrt (∑ i ∈ F, (shift + μ i) ^ (m + 2) * (c i) ^ 2)
    have hJ := hCm A u v (shiftedJacobi_finsetSmoothNormalSection A hsphere F c μ U hU shift)
    simp only [← norm_smoothLinkSobolev A hsphere] at hJ
    have hw : (∑ i ∈ F, (shift + μ i) ^ m * (e i) ^ 2) =
        ∑ i ∈ F, (shift + μ i) ^ (m + 2) * (c i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [e, mul_pow, pow_add, mul_assoc]
    have hv : ‖smoothLinkSobolev A hsphere m v‖ ≤ D * R := by
      have h := hDm A ι F e μ U b hb hμ hU hrep
      simpa only [R, v, hw] using h
    have hu : ‖smoothLinkSobolev A hsphere 0 u‖ ≤ R := by
      rw [norm_smoothLinkSobolev_zero_finset_eigenmodes A hsphere F c U hb hrep]
      apply Real.sqrt_le_sqrt
      refine Finset.sum_le_sum fun i _ => ?_
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (hμ i))
    change ‖smoothLinkSobolev A hsphere (m + 2) u‖ ≤ C * (D + 1) * R
    exact hJ.trans (by
      calc
        _ ≤ C * (D * R + R) := mul_le_mul_of_nonneg_left (add_le_add hv hu) hC
        _ = _ := by ring)

end Schauder
