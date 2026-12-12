import Schauder.Geometry.Link.Spectral.LinkHighSobolevProjection
import Schauder.Estimates.Superlinear.Spectral.SuperlinearRealGraphRescaling

/-! Reconstruct the geometric Sobolev rows from the positive Jacobi graph rows. -/

namespace Schauder

open scoped InnerProductSpace ENNReal

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- A change of Sobolev order rescales the same order-zero coefficient. -/
theorem linkHighSobolevCLM_spectral_coefficient (A : LinkAtlas l Γ) {k r s : ℕ}
    {I : Type*} (b : HilbertBasis I ℝ ↥(superlinearSubspace A k)) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ 1 + μ i)
    (E : ∀ j : ℕ, ↥(linkHighSobolevSubspace A k j) ≃L[ℝ] lp (fun _ : I => ℝ) 2)
    (hE : ∀ j u i, E j u i = Real.sqrt ((1 + μ i) ^ j) *
      ⟪(b i).val, lowerLinkJet A (Nat.zero_le j) u.val⟫_ℝ)
    (h : r ≤ s) (u : ↥(linkHighSobolevSubspace A k s)) (i : I) :
    E s u i = Real.sqrt ((1 + μ i) ^ (s - r)) * E r (lowerLinkHighSobolevCLM A k h u) i := by
  have hp : (1 + μ i) ^ s = (1 + μ i) ^ (s - r) * (1 + μ i) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hE s, hE r, lowerLinkHighSobolevCLM_val, lowerLinkJet_lowerLinkSobolevCLM,
    hp, Real.sqrt_mul (pow_nonneg (hμ i) _), mul_assoc]

private theorem norm_comp_apply_le_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (R : E →L[ℝ] E) {c d : ℝ} (hT : ‖T‖ ≤ c) (hR : ‖R‖ ≤ d) (x : E) :
    ‖T.comp R x‖ ≤ (c * d) * ‖x‖ := by
  rw [ContinuousLinearMap.comp_apply, mul_assoc]
  exact (T.le_of_opNorm_le hT _).trans
    (mul_le_mul_of_nonneg_left (R.le_of_opNorm_le hR x) ((norm_nonneg _).trans hT))

set_option maxHeartbeats 900000 in
/-- The first and second graph rows admit bounded reconstructions into the
geometric Sobolev spaces of the appropriate orders. -/
theorem exists_linkHighSobolev_graphRowReconstruction (A : LinkAtlas l Γ) (k s : ℕ)
    {I : Type*} (b : HilbertBasis I ℝ ↥(superlinearSubspace A k)) (μ : I → ℝ)
    {gap : ℝ} (hgap : 0 < gap) (heigen : ∀ i, gap ≤ μ i - ((k : ℝ) - 1))
    (E : ∀ j : ℕ, ↥(linkHighSobolevSubspace A k j) ≃L[ℝ] lp (fun _ : I => ℝ) 2)
    (hE : ∀ j u i, E j u i = Real.sqrt ((1 + μ i) ^ j) *
      ⟪(b i).val, lowerLinkJet A (Nat.zero_le j) u.val⟫_ℝ)
    {D : ℕ → ℝ} (hD : ∀ j, ‖(E j).symm.toContinuousLinearMap‖ ≤ D j) :
    let lam (i : I) := μ i - ((k : ℝ) - 1)
    ∃ (R₁ : lp (fun _ : I => ℝ) 2 →L[ℝ] ↥(linkHighSobolevSubspace A k (s + 1)))
      (R₂ : lp (fun _ : I => ℝ) 2 →L[ℝ] ↥(linkHighSobolevSubspace A k (s + 2))),
      (∀ x, ‖R₁ x‖ ≤ (D (s + 1) * Real.sqrt (1 + (k : ℝ) / gap)) * ‖x‖) ∧
      (∀ x, ‖R₂ x‖ ≤ (D (s + 2) * (1 + (k : ℝ) / gap)) * ‖x‖) ∧
      (∀ x i, Real.sqrt (lam i) * E s (lowerLinkHighSobolevCLM A k (by omega) (R₁ x)) i = x i) ∧
      (∀ x i, lam i * E s (lowerLinkHighSobolevCLM A k (by omega) (R₂ x)) i = x i) := by
  intro lam
  obtain ⟨D₁, D₂, hn₁, hn₂, hD₁, hD₂⟩ := exists_superlinear_realGraphRescaling lam hgap
    (Nat.cast_nonneg k) heigen
  let R₁ := (E (s + 1)).symm.toContinuousLinearMap.comp D₁
  let R₂ := (E (s + 2)).symm.toContinuousLinearMap.comp D₂
  have hmu (i : I) : lam i + (k : ℝ) = 1 + μ i := by dsimp only [lam]; ring
  have hpos (i : I) : 0 < lam i := hgap.trans_le (heigen i)
  have hmupos (i : I) : 0 < 1 + μ i := by rw [← hmu i]; exact add_pos_of_pos_of_nonneg (hpos i) (Nat.cast_nonneg k)
  refine ⟨R₁, R₂, ?_, ?_, ?_, ?_⟩
  · exact @norm_comp_apply_le_bound (lp (fun _ : I => ℝ) 2) ↥(linkHighSobolevSubspace A k (s + 1))
      inferInstance inferInstance inferInstance (instNormedSpaceLinkHighSobolevSubspace A)
      (E (s + 1)).symm.toContinuousLinearMap D₁ _ _ (hD (s + 1)) hn₁
  · exact @norm_comp_apply_le_bound (lp (fun _ : I => ℝ) 2) ↥(linkHighSobolevSubspace A k (s + 2))
      inferInstance inferInstance inferInstance (instNormedSpaceLinkHighSobolevSubspace A)
      (E (s + 2)).symm.toContinuousLinearMap D₂ _ _ (hD (s + 2)) hn₂
  · intro x i
    let z := E s (lowerLinkHighSobolevCLM A k (show s ≤ s + 1 by omega) (R₁ x)) i
    have heq := linkHighSobolevCLM_spectral_coefficient A b μ (fun j => (hmupos j).le) E hE
      (show s ≤ s + 1 by omega) (R₁ x) i
    have hR : E (s + 1) (R₁ x) = D₁ x := (E (s + 1)).apply_symm_apply _
    rw [hR, hD₁, show s + 1 - s = 1 by omega, pow_one, ← hmu i] at heq
    change Real.sqrt (lam i) * z = x i
    change Real.sqrt (lam i + k) / Real.sqrt (lam i) * x i = Real.sqrt (lam i + k) * z at heq
    have hsqrt : 0 < Real.sqrt (lam i + k) := Real.sqrt_pos.2 (by rw [hmu i]; exact hmupos i)
    apply mul_left_cancel₀ hsqrt.ne'
    calc
      _ = Real.sqrt (lam i) * (Real.sqrt (lam i + k) * z) := by ring
      _ = _ := by
        rw [← heq]
        field_simp [(Real.sqrt_pos.2 (hpos i)).ne'] <;> ring
  · intro x i
    let z := E s (lowerLinkHighSobolevCLM A k (show s ≤ s + 2 by omega) (R₂ x)) i
    have heq := linkHighSobolevCLM_spectral_coefficient A b μ (fun j => (hmupos j).le) E hE
      (show s ≤ s + 2 by omega) (R₂ x) i
    have hR : E (s + 2) (R₂ x) = D₂ x := (E (s + 2)).apply_symm_apply _
    rw [hR, hD₂, show s + 2 - s = 2 by omega, Real.sqrt_sq (hmupos i).le, ← hmu i] at heq
    change lam i * z = x i
    change (lam i + k) / lam i * x i = (lam i + k) * z at heq
    have hn : lam i + k ≠ 0 := by rw [hmu i]; exact (hmupos i).ne'
    apply mul_left_cancel₀ hn
    calc
      _ = lam i * ((lam i + k) * z) := by ring
      _ = _ := by
        rw [← heq]
        field_simp [(hpos i).ne'] <;> ring

end Schauder
