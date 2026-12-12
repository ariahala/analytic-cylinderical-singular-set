import Schauder.Geometry.Link.Spectral.LinkHighHilbertBasis
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open scoped BigOperators InnerProductSpace

theorem link_finite_high_shifted_inverse_bound
    {l d k N : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    {γ : ℝ} (hγ : is_spectral_exponent A k γ)
    (b : Fin N → LinkJetL2 A 0) (μ : Fin N → ℝ)
    (hb : Orthonormal ℝ b)
    (hμ : ∀ i, (k : ℝ) - 1 < μ i ∧ b i ∈ linkEigenJets A (μ i))
    (c : Fin N → ℝ) :
    (γ * (γ + (k : ℝ))) ^ 2 * ‖∑ i, c i • b i‖ ^ 2 ≤
      ‖∑ i, ((μ i - ((k : ℝ) - 1)) * c i) • b i‖ ^ 2 := by
  let gap : ℝ := γ * (γ + (k : ℝ))
  let shifted (i : Fin N) : ℝ := μ i - ((k : ℝ) - 1)
  change gap ^ 2 * ‖∑ i, c i • b i‖ ^ 2 ≤
    ‖∑ i, (shifted i * c i) • b i‖ ^ 2
  have hb_ne (i : Fin N) : b i ≠ 0 := by
    intro hzero
    have hn := hb.1 i
    rw [hzero, norm_zero] at hn
    exact zero_ne_one hn
  have hleast := isLeast_shifted_link_eigenvalue hγ
  have hgap_le (i : Fin N) : gap ≤ shifted i := by
    apply hleast.2
    exact ⟨μ i, (hμ i).1, ⟨b i, (hμ i).2, hb_ne i⟩, rfl⟩
  have hγ_pos : 0 < γ := hγ.1.1
  have hgap_pos : 0 < gap :=
    mul_pos hγ_pos (add_pos_of_pos_of_nonneg hγ_pos (Nat.cast_nonneg k))
  have hnorm (w : Fin N → ℝ) :
      ‖∑ i, w i • b i‖ ^ 2 = ∑ i, (w i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hb.1 i]
      ring
    · intro j _ hji
      simp only [real_inner_smul_left, real_inner_smul_right, hb.2 hji.symm, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hnorm c, hnorm (fun i => shifted i * c i), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    gap ^ 2 * (c i) ^ 2 ≤ (shifted i) ^ 2 * (c i) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hgap_pos.le (hgap_le i) 2) (sq_nonneg (c i))
    _ = (shifted i * c i) ^ 2 := (mul_pow (shifted i) (c i) 2).symm

end Schauder
