import Schauder.Estimates.Superlinear.Spectral.SuperlinearSobolevEstimate
import Schauder.Geometry.Sphere.Spectral.HmSobolevGraphReconstruction
import Schauder.Geometry.Sphere.Spectral.HmAngularSpectralGraph

/-! Apply the weighted spectral estimate to the completed high sphere spaces. -/

namespace Schauder

open scoped InnerProductSpace NNReal ENNReal

open private superlinearEstimateAtExponent superlinearIndicialRoot superlinearIndicialRoot_spec
  from Schauder.SuperlinearEstimate

set_option maxHeartbeats 1000000 in
/-- The sphere comparison at orders four through six gives the weighted
estimate with an atlas-independent constant and the indicial root for gap four. -/
theorem exists_superlinearEstimateAtExponent_hm_of_spectral_scale
    (k n : ℕ) (α : ℝ≥0) (hα : 0 < α)
    (hinj : ∀ P : LinkAtlas 2 hmSphere,
      Function.Injective (lowerHmSobolevCLM P (show 4 ≤ 6 by decide)))
    (hscale : ∃ (B : ℝ≥0) (D : Fin 3 → ℝ≥0), ∀ P : LinkAtlas 2 hmSphere,
      ∃ (I : Set ℕ) (b : HilbertBasis I ℝ (HmSobolev P 0)) (μ : I → ℝ),
        (∀ i, 4 ≤ μ i ∧ b i ∈ hmHighEigenjets P (μ i)) ∧
        ∃ E : ∀ j : Fin 3, HmSobolev P (4 + j.val) ≃L[ℝ] lp (fun _ : I => ℝ) 2,
          (∀ j u i, E j u i = Real.sqrt ((μ i + 2) ^ (4 + j.val)) *
            ⟪(b i).val, hmLowerJet P (Nat.zero_le (4 + j.val)) u.val⟫_ℝ) ∧
          ‖(E 0).toContinuousLinearMap‖ ≤ B ∧ ∀ j, ‖(E j).symm.toContinuousLinearMap‖ ≤ D j) :
    ∃ C : ℝ≥0, ∀ P : LinkAtlas 2 hmSphere,
      superlinearEstimateAtExponent (E := HmSobolev P 4) (E₁ := HmSobolev P 5) (E₂ := HmSobolev P 6)
        k n α C (superlinearIndicialRoot k 4) (fun _ => True) (fun _ => True)
        (fun u v => hmLowerJet P (show 4 ≤ 5 by decide) u.val = v.val)
        (fun u v => hmLowerJet P (show 4 ≤ 6 by decide) u.val = v.val) (has_hm_angular_image P (s := 4)) := by
  let γ := superlinearIndicialRoot k 4
  by_cases hαγ : (α : ℝ) < min 1 γ
  swap
  · exact ⟨0, fun _ h => (hαγ h).elim⟩
  have hα₁ : α < 1 := by exact_mod_cast (lt_min_iff.mp hαγ).1
  have hg : (4 : ℝ) = γ * (γ + (k : ℝ)) :=
    (superlinearIndicialRoot_spec k (show (0 : ℝ) < 4 by norm_num)).2.symm
  obtain ⟨B, D, hscale⟩ := hscale
  let M := D 0 + 2 * (D 1 + D 2)
  have hD₀ : (D 0 : ℝ) ≤ M := by
    change (D 0 : ℝ) ≤ ↑(D 0 + 2 * (D 1 + D 2))
    exact_mod_cast (le_add_of_nonneg_right (show 0 ≤ 2 * (D 1 + D 2) by positivity) :
      D 0 ≤ D 0 + 2 * (D 1 + D 2))
  have hM₁ : (D 1 : ℝ) * Real.sqrt (1 + 2 / 4) ≤ M := by
    have hsq : Real.sqrt (1 + 2 / 4) ≤ 2 := by
      apply Real.sqrt_le_iff.mpr
      norm_num
    calc
      _ ≤ (D 1 : ℝ) * 2 := mul_le_mul_of_nonneg_left hsq (D 1).coe_nonneg
      _ ≤ _ := by simp only [M, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]; linarith [(D 0).coe_nonneg, (D 2).coe_nonneg]
  have hM₂ : (D 2 : ℝ) * (1 + 2 / 4) ≤ M := by
    simp only [M, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    linarith [(D 0).coe_nonneg, (D 1).coe_nonneg, (D 2).coe_nonneg]
  obtain ⟨C, hC⟩ := exists_superlinearEstimateAtExponent_of_spectral_coordinates k n hα hα₁
    (lt_min_iff.mp hαγ).2 hg B M
  refine ⟨C, fun P => ?_⟩
  obtain ⟨I, b, μ, hμ, E, hE, hB, hD⟩ := hscale P
  have hgap : ∀ i, 4 ≤ μ i := fun i => (hμ i).1
  obtain ⟨R₁, R₂, hR₁, hR₂, hc₁, hc₂⟩ :=
    exists_hmSobolev_graphRowReconstruction P 4 b μ (show (0 : ℝ) < 4 by norm_num) hgap E hE hD
  let L₁ := lowerHmSobolevCLM P (show 4 ≤ 5 by decide)
  let L₂ := lowerHmSobolevCLM P (show 4 ≤ 6 by decide)
  have hJ (u : HmSobolev P 6) (v : HmSobolev P 4) :
      has_hm_angular_image P u v ↔ ∀ i, E 0 v i = μ i * E 0 (L₂ u) i := by
    rw [has_hm_angular_image_iff_eigenjet_coefficients P b μ (fun i => (hμ i).2) u v]
    have hc (i : I) : E 0 v i = Real.sqrt ((μ i + 2) ^ 4) *
        ⟪(b i).val, hmLowerJet P (Nat.zero_le 4) v.val⟫_ℝ := hE 0 v i
    have hd (i : I) : E 0 (L₂ u) i = Real.sqrt ((μ i + 2) ^ 4) *
        ⟪(b i).val, hmLowerJet P (Nat.zero_le 6) u.val⟫_ℝ := by
      have h := hE 0 (L₂ u) i
      change E 0 (L₂ u) i = Real.sqrt ((μ i + 2) ^ 4) *
        ⟪(b i).val, hmLowerJet P (Nat.zero_le 4) (lowerHmSobolevCLM P (show 4 ≤ 6 by decide) u).val⟫_ℝ at h
      rwa [lowerHmSobolevCLM_val, hmLowerJet_lowerHmLowerJet] at h
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · rw [hc, hd, h i]
      ring
    · have hh := h i
      rw [hc, hd, mul_left_comm (μ i)] at hh
      have hn : Real.sqrt ((μ i + 2) ^ 4) ≠ 0 :=
        (Real.sqrt_pos.2 (pow_pos (by linarith [hgap i]) _)).ne'
      exact mul_left_cancel₀ hn hh
  let e : I ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have h := hC I (HmSobolev P 4) (HmSobolev P 5) (HmSobolev P 6) e μ hgap
    (E 0) L₁ L₂ R₁ R₂ (has_hm_angular_image P (s := 4)) hB ((hD 0).trans hD₀)
    (fun x => (hR₁ x).trans (mul_le_mul_of_nonneg_right hM₁ (norm_nonneg _)))
    (fun x => (hR₂ x).trans (mul_le_mul_of_nonneg_right hM₂ (norm_nonneg _))) (hinj P) hc₁ hc₂ hJ
  have hl₁ : (fun (u : HmSobolev P 5) (v : HmSobolev P 4) => L₁ u = v) =
      (fun u v => hmLowerJet P (show 4 ≤ 5 by decide) u.val = v.val) := by
    funext u v
    apply propext
    change (lowerHmSobolevCLM P (show 4 ≤ 5 by decide) u = v) ↔ _
    rw [← Subtype.val_inj, lowerHmSobolevCLM_val]
  have hl₂ : (fun (u : HmSobolev P 6) (v : HmSobolev P 4) => L₂ u = v) =
      (fun u v => hmLowerJet P (show 4 ≤ 6 by decide) u.val = v.val) := by
    funext u v
    apply propext
    change (lowerHmSobolevCLM P (show 4 ≤ 6 by decide) u = v) ↔ _
    rw [← Subtype.val_inj, lowerHmSobolevCLM_val]
  rw [hl₁, hl₂] at h
  exact h

end Schauder
