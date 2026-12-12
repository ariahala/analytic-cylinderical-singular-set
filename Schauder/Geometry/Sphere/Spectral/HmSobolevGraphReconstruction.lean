import Schauder.Geometry.Sphere.Sobolev.HmSobolevRestriction
import Schauder.Estimates.Superlinear.Spectral.SuperlinearRealGraphRescaling
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Bounded reconstruction of the two sphere Sobolev rows from the
positive angular graph rows. -/

namespace Schauder

open scoped InnerProductSpace ENNReal

/-- The order-dependent weights of the sphere represent the same order-zero
coefficient after forgetting derivatives. -/
theorem lowerHmSobolevCLM_spectral_coefficient (P : LinkAtlas 2 hmSphere)
    {r s : ℕ} {I : Type*} (b : HilbertBasis I ℝ (HmSobolev P 0)) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i + 2)
    (Eᵣ : HmSobolev P r ≃L[ℝ] lp (fun _ : I => ℝ) 2)
    (Eₛ : HmSobolev P s ≃L[ℝ] lp (fun _ : I => ℝ) 2)
    (hr : ∀ u i, Eᵣ u i = Real.sqrt ((μ i + 2) ^ r) *
      ⟪(b i).val, hmLowerJet P (Nat.zero_le r) u.val⟫_ℝ)
    (hs : ∀ u i, Eₛ u i = Real.sqrt ((μ i + 2) ^ s) *
      ⟪(b i).val, hmLowerJet P (Nat.zero_le s) u.val⟫_ℝ)
    (h : r ≤ s) (u : HmSobolev P s) (i : I) :
    Eₛ u i = Real.sqrt ((μ i + 2) ^ (s - r)) * Eᵣ (lowerHmSobolevCLM P h u) i := by
  have hp : (μ i + 2) ^ s = (μ i + 2) ^ (s - r) * (μ i + 2) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hs, hr, lowerHmSobolevCLM_val, hmLowerJet_lowerHmLowerJet,
    hp, Real.sqrt_mul (pow_nonneg (hμ i) _), mul_assoc]

/-- Multiplying a graph row by its uniformly bounded diagonal ratio
reconstructs the corresponding higher sphere Sobolev jet. -/
theorem exists_hmSobolev_graphRowReconstruction (P : LinkAtlas 2 hmSphere) (s : ℕ)
    {I : Type*} (b : HilbertBasis I ℝ (HmSobolev P 0)) (μ : I → ℝ)
    {gap : ℝ} (hgap : 0 < gap) (hμ : ∀ i, gap ≤ μ i)
    (E : ∀ j : Fin 3, HmSobolev P (s + j.val) ≃L[ℝ] lp (fun _ : I => ℝ) 2)
    (hE : ∀ j u i, E j u i = Real.sqrt ((μ i + 2) ^ (s + j.val)) *
      ⟪(b i).val, hmLowerJet P (Nat.zero_le (s + j.val)) u.val⟫_ℝ)
    {D : Fin 3 → ℝ} (hD : ∀ j, ‖(E j).symm.toContinuousLinearMap‖ ≤ D j) :
    ∃ (R₁ : lp (fun _ : I => ℝ) 2 →L[ℝ] HmSobolev P (s + 1))
      (R₂ : lp (fun _ : I => ℝ) 2 →L[ℝ] HmSobolev P (s + 2)),
      (∀ x, ‖R₁ x‖ ≤ (D 1 * Real.sqrt (1 + 2 / gap)) * ‖x‖) ∧
      (∀ x, ‖R₂ x‖ ≤ (D 2 * (1 + 2 / gap)) * ‖x‖) ∧
      (∀ x i, Real.sqrt (μ i) * E 0 (lowerHmSobolevCLM P (by omega) (R₁ x)) i = x i) ∧
      (∀ x i, μ i * E 0 (lowerHmSobolevCLM P (by omega) (R₂ x)) i = x i) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hb₁, hb₂⟩ :=
    exists_superlinear_realGraphRescaling μ hgap (by norm_num : (0 : ℝ) ≤ 2) hμ
  let R₁ := (E 1).symm.toContinuousLinearMap.comp B₁
  let R₂ := (E 2).symm.toContinuousLinearMap.comp B₂
  have hpos (i : I) : 0 < μ i := hgap.trans_le (hμ i)
  have hshift (i : I) : 0 < μ i + 2 := add_pos_of_pos_of_nonneg (hpos i) (by norm_num)
  have hn (j : Fin 3) : 0 ≤ D j := (norm_nonneg (E j).symm.toContinuousLinearMap).trans (hD j)
  refine ⟨R₁, R₂, ?_, ?_, ?_, ?_⟩
  · have h : ‖R₁‖ ≤ D 1 * Real.sqrt (1 + 2 / gap) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hD 1) hB₁ (norm_nonneg _) (hn 1))
    exact R₁.le_of_opNorm_le h
  · have h : ‖R₂‖ ≤ D 2 * (1 + 2 / gap) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hD 2) hB₂ (norm_nonneg _) (hn 2))
    exact R₂.le_of_opNorm_le h
  · intro x i
    let z := E 0 (lowerHmSobolevCLM P (show s ≤ s + 1 by omega) (R₁ x)) i
    have heq := lowerHmSobolevCLM_spectral_coefficient P b μ (fun j => (hshift j).le)
      (E 0) (E 1) (hE 0) (hE 1) (show s ≤ s + 1 by omega) (R₁ x) i
    have hR : E 1 (R₁ x) = B₁ x := (E 1).apply_symm_apply _
    rw [hR, hb₁] at heq
    change Real.sqrt (μ i + 2) / Real.sqrt (μ i) * x i =
      Real.sqrt ((μ i + 2) ^ (s + 1 - s)) * z at heq
    rw [show s + 1 - s = 1 by omega, pow_one] at heq
    change Real.sqrt (μ i) * z = x i
    change Real.sqrt (μ i + 2) / Real.sqrt (μ i) * x i = Real.sqrt (μ i + 2) * z at heq
    apply mul_left_cancel₀ (Real.sqrt_pos.2 (hshift i)).ne'
    calc
      _ = Real.sqrt (μ i) * (Real.sqrt (μ i + 2) * z) := by ring
      _ = _ := by
        rw [← heq]
        field_simp [(Real.sqrt_pos.2 (hpos i)).ne']
  · intro x i
    let z := E 0 (lowerHmSobolevCLM P (show s ≤ s + 2 by omega) (R₂ x)) i
    have heq := lowerHmSobolevCLM_spectral_coefficient P b μ (fun j => (hshift j).le)
      (E 0) (E 2) (hE 0) (hE 2) (show s ≤ s + 2 by omega) (R₂ x) i
    have hR : E 2 (R₂ x) = B₂ x := (E 2).apply_symm_apply _
    rw [hR, hb₂] at heq
    change (μ i + 2) / μ i * x i = Real.sqrt ((μ i + 2) ^ (s + 2 - s)) * z at heq
    rw [show s + 2 - s = 2 by omega, Real.sqrt_sq (hshift i).le] at heq
    change μ i * z = x i
    change (μ i + 2) / μ i * x i = (μ i + 2) * z at heq
    apply mul_left_cancel₀ (hshift i).ne'
    calc
      _ = μ i * ((μ i + 2) * z) := by ring
      _ = _ := by
        rw [← heq]
        field_simp [(hpos i).ne']

end Schauder
