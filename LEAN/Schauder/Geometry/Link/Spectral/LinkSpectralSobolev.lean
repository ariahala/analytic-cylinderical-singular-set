import Schauder.Geometry.Link.Spectral.LinkFiniteSmoothSpectralEstimate
import Schauder.Geometry.Link.Spectral.LinkSmoothSpectralBessel
import Schauder.Geometry.Link.Spectral.LinkSmoothCoefficientClosure
import Schauder.Geometry.Link.Spectral.LinkHighSobolevCompletion
import Schauder.Geometry.Link.Spectral.LinkHighHilbertBasis

/-! The geometric Sobolev scale of the superlinear minimal-link block
agrees with the weighted Jacobi coefficient scale. -/

namespace Schauder

open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- On the high Jacobi block the completed geometric `H^s` is continuously
linearly equivalent to `ℓ²` via the coefficients weighted by `√((1+μ)^s)`.
Both norm bounds are uniform in the atlas and in the choice of eigenbasis. -/
theorem exists_uniform_linkHighSobolev_spectral_equiv
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (A : LinkAtlas l Γ) (k : ℕ), 1 ≤ k →
      ∀ (I : Set ℕ) (b : HilbertBasis I ℝ ↥(superlinearSubspace A k)) (μ : I → ℝ),
        (∀ i, (k : ℝ) - 1 < μ i ∧ (b i).val ∈ linkEigenJets A (μ i)) →
        ∃ E : ↥(linkHighSobolevSubspace A k s) ≃L[ℝ] lp (fun _ : I => ℝ) 2,
          (∀ u i, E u i = Real.sqrt ((1 + μ i) ^ s) *
             ⟪(b i).val, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ) ∧
          ‖E.toContinuousLinearMap‖ ≤ C ∧ ‖E.symm.toContinuousLinearMap‖ ≤ D := by
  obtain ⟨M, hM, henergy⟩ := exists_uniform_shiftedJacobi_orderOne_energy_comparison (l := l) hsphere
  obtain ⟨C, hC, hBessel⟩ := exists_uniform_sum_shifted_pow_value_coeff_sq_le
    hsphere hM henergy s
  obtain ⟨D, hD, hFinite⟩ := exists_uniform_finsetSmoothEigenmodes_norm_le hsphere M henergy s
  have hMp : 0 ≤ M ^ s := pow_nonneg (zero_le_one.trans hM) _
  refine ⟨C, D * Real.sqrt (M ^ s), hC, mul_nonneg hD (Real.sqrt_nonneg _), ?_⟩
  intro A k hk I b μ hbμ
  let b₀ (i : I) : LinkJetL2 A 0 := (b i).val
  have hb₀ : Orthonormal ℝ b₀ :=
    (superlinearSubspace A k).subtypeₗᵢ.orthonormal_comp_iff.2 b.orthonormal
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hμ (i : I) : 0 ≤ μ i := by linarith only [hkR, (hbμ i).1]
  have hMμ (i : I) : 1 ≤ M + μ i := by linarith only [hM, hμ i]
  obtain ⟨U, hU, hrep⟩ := exists_smooth_eigenmode_representatives A hsphere b₀ μ
    (fun i => (hbμ i).2)
  let w (i : I) := Real.sqrt ((1 + μ i) ^ s)
  have hw (i : I) : 0 < w i := Real.sqrt_pos.2 (pow_pos (by linarith only [hμ i]) _)
  have hw_sq (i : I) : (w i) ^ 2 = (1 + μ i) ^ s := Real.sq_sqrt
    (pow_nonneg (by linarith only [hμ i]) _)
  have hpowers (i : I) :
      (1 + μ i) ^ s ≤ (M + μ i) ^ s ∧ (M + μ i) ^ s ≤ M ^ s * (1 + μ i) ^ s := by
    have hp₁ : 0 ≤ (1 + μ i) ^ s := pow_nonneg (by linarith only [hμ i]) _
    have hp₂ : 0 ≤ (M + μ i) ^ s := pow_nonneg (zero_le_one.trans (hMμ i)) _
    obtain ⟨h₁, h₂⟩ := sqrt_one_add_pow_le_sqrt_shifted_pow hM (hμ i) s
    constructor
    · have h := (sq_le_sq₀ (Real.sqrt_nonneg ((1 + μ i) ^ s)) (Real.sqrt_nonneg _)).2 h₁
      simpa only [Real.sq_sqrt hp₁, Real.sq_sqrt hp₂] using h
    · have h := (sq_le_sq₀ (Real.sqrt_nonneg ((M + μ i) ^ s))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 h₂
      simpa only [mul_pow, Real.sq_sqrt hMp, Real.sq_sqrt hp₁, Real.sq_sqrt hp₂] using h
  apply exists_linkHighSobolev_coeff_equiv A hsphere b w hw hC
    (mul_nonneg hD (Real.sqrt_nonneg _))
  · intro u F
    calc
      (∑ i ∈ F, (w i * ⟪b₀ i, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ) ^ 2) =
          ∑ i ∈ F, (1 + μ i) ^ s * ⟪b₀ i, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ ^ 2 := by
        exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, hw_sq]
      _ ≤ ∑ i ∈ F, (M + μ i) ^ s * ⟪b₀ i, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hpowers i).1 (sq_nonneg _)
      _ ≤ (C * ‖u‖) ^ 2 :=
        sum_weighted_sq_value_coeff_le_of_smooth A hsphere (fun i => (M + μ i) ^ s)
          b₀ F C (hBessel A I μ U b₀ hb₀ hU hrep F) u.val
  · intro F c
    let a (i : I) := c i / w i
    let u := finsetSmoothNormalSection A F a U
    refine ⟨smoothLinkSobolev A hsphere s u, ?_, ?_⟩
    · rw [lowerLinkJet_smoothLinkSobolev, smoothLinkSobolev_zero_finset_eigenmodes A hsphere F a U b₀ hrep]
    have hsum : (∑ i ∈ F, (M + μ i) ^ s * (a i) ^ 2) ≤ M ^ s * ∑ i ∈ F, (c i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have ha : w i * a i = c i := by
        dsimp only [a]
        field_simp [(hw i).ne']
      calc
        _ ≤ (M ^ s * (1 + μ i) ^ s) * (a i) ^ 2 :=
          mul_le_mul_of_nonneg_right (hpowers i).2 (sq_nonneg _)
        _ = _ := by rw [mul_assoc, ← hw_sq, ← mul_pow, ha]
    calc
      ‖smoothLinkSobolev A hsphere s u‖ ≤ D * Real.sqrt (∑ i ∈ F, (M + μ i) ^ s * (a i) ^ 2) :=
        hFinite A I F a μ U b₀ hb₀ hMμ hU hrep
      _ ≤ D * Real.sqrt (M ^ s * ∑ i ∈ F, (c i) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) hD
      _ = _ := by rw [Real.sqrt_mul hMp, mul_assoc]

/-- One smooth high Jacobi basis works for the completed geometric Sobolev
spaces at every order, with constants chosen before the atlas. -/
theorem exists_uniform_linkHighSobolev_spectral_scale
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ C D : ℕ → ℝ, (∀ s, 0 ≤ C s) ∧ (∀ s, 0 ≤ D s) ∧
      ∀ (A : LinkAtlas l Γ) (k : ℕ), 1 ≤ k → ∀ γ, is_spectral_exponent A k γ →
        ∃ (I : Set ℕ) (b : HilbertBasis I ℝ ↥(superlinearSubspace A k)) (μ : I → ℝ),
          (∀ i, (k : ℝ) - 1 < μ i ∧ (b i).val ∈ linkEigenJets A (μ i)) ∧
          ∀ s, ∃ E : ↥(linkHighSobolevSubspace A k s) ≃L[ℝ] lp (fun _ : I => ℝ) 2,
            (∀ u i, E u i = Real.sqrt ((1 + μ i) ^ s) *
              ⟪(b i).val, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ) ∧
            ‖E.toContinuousLinearMap‖ ≤ C s ∧ ‖E.symm.toContinuousLinearMap‖ ≤ D s := by
  classical
  choose C D hC hD hcomparison using
    fun s => exists_uniform_linkHighSobolev_spectral_equiv (l := l) hsphere s
  refine ⟨C, D, hC, hD, ?_⟩
  intro A k hk γ hγ
  obtain ⟨I, b, μ, hμ⟩ := exists_superlinear_hilbert_basis A hsphere hγ
  exact ⟨I, b, μ, hμ, fun s => hcomparison s A k hk I b μ hμ⟩

end Schauder
