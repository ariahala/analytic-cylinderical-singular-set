import Schauder.Geometry.Sphere.Spectral.HmSmoothSpectralCompletion
import Schauder.Geometry.Sphere.Spectral.HmSmoothSpectralBessel
import Schauder.Geometry.Sphere.Spectral.HmFiniteSmoothSpectralEstimate

/-! The completed sphere Sobolev scale is equivalent to the weighted
coordinates of the high tangent eigenbasis. -/

namespace Schauder

open scoped InnerProductSpace ENNReal NNReal

/-- In every atlas the genuine high sphere Sobolev jets are equivalently
the square-summable coefficients weighted by `√((μ+2)^s)`. The bounds in
both directions depend only on the Sobolev order. -/
theorem exists_uniform_hmSobolev_spectral_equiv (s : ℕ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (P : LinkAtlas 2 hmSphere)
      (I : Set ℕ) (b : HilbertBasis I ℝ (HmSobolev P 0)) (μ : I → ℝ),
      (∀ i, 4 ≤ μ i ∧ b i ∈ hmSmoothEigenjets P (μ i)) →
      ∃ E : HmSobolev P s ≃L[ℝ] lp (fun _ : I => ℝ) 2,
        (∀ u i, E u i = Real.sqrt ((μ i + 2) ^ s) *
          ⟪(b i).val, hmLowerJet P (Nat.zero_le s) u.val⟫_ℝ) ∧
        ‖E.toContinuousLinearMap‖ ≤ C ∧ ‖E.symm.toContinuousLinearMap‖ ≤ D := by
  obtain ⟨C, hC, hCbound⟩ := exists_uniform_hm_weighted_value_coeff_sq_bound s
  obtain ⟨D, hD, hDbound⟩ := exists_uniform_hm_finsetSmoothEigenmodes_norm_le s
  refine ⟨C, D, hC, hD, ?_⟩
  intro P I b μ hbμ
  obtain ⟨U, hRep, hEig⟩ := exists_smoothHmEigenmode_representatives P b μ (fun i => (hbμ i).2)
  let b₀ (i : I) := (b i).val
  have hOrtho : Orthonormal ℝ b₀ :=
    (hmHighSobolevSubspace P 0).subtypeₗᵢ.orthonormal_comp_iff.2 b.orthonormal
  have hμ (i : I) : 4 ≤ μ i := (hbμ i).1
  have hShift (a : I) (i : Fin P.count) (p : (P.param i).source) :
      hmShiftedAngularAt P 1 (U a) i p = (μ a + 2) • (U a).val (P.param i p.val) := by
    rw [hmShiftedAngularAt, one_smul, add_smul, hEig a i p.val p.property, two_smul]
    abel
  refine exists_hmSobolev_spectral_equiv_of_smooth_bounds P s b μ
    (fun i => (show (0 : ℝ) ≤ 4 by norm_num).trans (hμ i)) U hRep hC hD ?_ ?_
  · exact hCbound P I b₀ μ U hOrtho hμ hShift hRep
  · exact fun F c => hDbound P I F c μ U b₀ hOrtho hμ hEig hRep

/-- Orders four through six use one and the same complete high eigenbasis,
with the operator-norm bounds chosen before the atlas. -/
theorem exists_uniform_hmSobolev_spectral_scale :
    ∃ (B : ℝ≥0) (D : Fin 3 → ℝ≥0), ∀ P : LinkAtlas 2 hmSphere,
      ∃ (I : Set ℕ) (b : HilbertBasis I ℝ (HmSobolev P 0)) (μ : I → ℝ),
        (∀ i, 4 ≤ μ i ∧ b i ∈ hmHighEigenjets P (μ i)) ∧
        ∃ E : ∀ j : Fin 3, HmSobolev P (4 + j.val) ≃L[ℝ] lp (fun _ : I => ℝ) 2,
          (∀ j u i, E j u i = Real.sqrt ((μ i + 2) ^ (4 + j.val)) *
            ⟪(b i).val, hmLowerJet P (Nat.zero_le (4 + j.val)) u.val⟫_ℝ) ∧
          ‖(E 0).toContinuousLinearMap‖ ≤ B ∧ ∀ j, ‖(E j).symm.toContinuousLinearMap‖ ≤ D j := by
  classical
  choose C D hC hD hEq using exists_uniform_hmSobolev_spectral_equiv
  refine ⟨⟨C 4, hC 4⟩, fun j => ⟨D (4 + j.val), hD (4 + j.val)⟩, ?_⟩
  intro P
  obtain ⟨I, b, μ, hbμ⟩ := P.exists_hmSmoothHighHilbertBasis
  choose E hE hOp hInv using fun j : Fin 3 => hEq (4 + j.val) P I b μ hbμ
  refine ⟨I, b, μ, ?_, E, hE, hOp 0, hInv⟩
  intro i
  obtain ⟨u, _, hLower, hGraph, _, _, _⟩ := (hbμ i).2
  exact ⟨(hbμ i).1, ⟨u, hLower, hGraph⟩⟩

end Schauder
