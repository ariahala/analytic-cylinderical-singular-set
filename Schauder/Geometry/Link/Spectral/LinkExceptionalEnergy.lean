import Schauder.Geometry.Link.Spectral.LinkOrderOneSpectralComparison

/-! First-order control of all finite sums of subthreshold Jacobi modes. -/

namespace Schauder

open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- At a fixed upper eigenvalue threshold the first-order energy of a
finite sum of orthonormal smooth eigenmodes is bounded by its order-zero
energy. The constant is valid for every atlas of the link. -/
theorem exists_uniform_orderOne_bound_finset_subthreshold_eigenmodes
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (A : LinkAtlas l Γ) {I : Type}
      (F : Finset I) (c μ : I → ℝ) (U : I → SmoothNormalSection A)
      (b : I → LinkJetL2 A 0), Orthonormal ℝ b →
      (∀ i, μ i ≤ (k : ℝ) - 1) →
      (∀ i, satisfies_link_eigen_equation A (μ i) (U i)) →
      (∀ i, (smoothLinkSobolev A hsphere 0 (U i)).val = b i) →
      ‖smoothLinkSobolev A hsphere 1 (finsetSmoothNormalSection A F c U)‖ ≤
        R * ‖∑ i ∈ F, c i • b i‖ := by
  obtain ⟨shift, hshift, henergy⟩ :=
    exists_uniform_shiftedJacobi_orderOne_energy_comparison (l := l) hsphere
  let K := shift + ((k : ℝ) - 1)
  have hK : 0 ≤ K := by
    dsimp only [K]
    linarith only [hshift, Nat.cast_nonneg (α := ℝ) k]
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro A I F c μ U b hb hμ hU hrep
  have hnorm : ‖∑ i ∈ F, c i • b i‖ ^ 2 = ∑ i ∈ F, (c i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hb.inner_sum]
    simp only [RCLike.conj_to_real, pow_two]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [norm_sq_smoothLinkSobolev, mul_pow, Real.sq_sqrt hK, hnorm, Finset.mul_sum]
  exact (link_orderOne_finset_eigenmode_normSq_comparison A hsphere shift
    (henergy A) F c μ U hU hb hrep).1.trans <|
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (add_le_add_right (hμ i) shift) (sq_nonneg (c i))

end Schauder
