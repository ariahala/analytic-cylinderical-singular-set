import Schauder.Estimates.Superlinear.Spectral.SuperlinearSobolevEstimate
import Schauder.Estimates.Superlinear.Spectral.SuperlinearLinkHighToAmbient
import Schauder.Geometry.Link.Jacobi.LinkHighJacobiSpectralGraph
import Schauder.Geometry.Link.Spectral.LinkHighSobolevGraphReconstruction
import Schauder.Geometry.Link.Spectral.LinkIntrinsicSpectralExponent

/-! The geometric minimal-link branch of Proposition 4.4. -/

namespace Schauder

open Metric
open scoped ENNReal NNReal InnerProductSpace

open private superlinearEstimateAtExponent superlinearIndicialRoot superlinearIndicialRoot_spec
  from Schauder.SuperlinearEstimate

private theorem spectral_weighted_shifted_jacobi_image_iff
    {l d k s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : 1 ≤ k) {I : Set ℕ} (b : HilbertBasis I ℝ ↥(superlinearSubspace A k)) (μ : I → ℝ)
    (hb : ∀ i, (k : ℝ) - 1 < μ i ∧ (b i).val ∈ linkEigenJets A (μ i))
    (E : ↥(linkHighSobolevSubspace A k s) ≃L[ℝ] lp (fun _ : I => ℝ) 2)
    (hE : ∀ u i, E u i = Real.sqrt ((1 + μ i) ^ s) *
      ⟪(b i).val, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ)
    (u : ↥(linkHighSobolevSubspace A k (s + 2))) (v : ↥(linkHighSobolevSubspace A k s)) :
    has_shifted_jacobi_image A k s u.val v.val ↔
      ∀ i, E v i = (μ i - ((k : ℝ) - 1)) * E (lowerLinkHighSobolevCLM A k (by omega) u) i := by
  have hu := (mem_linkHighSobolevSubspace_iff A _).1 u.property
  have hv := (mem_linkHighSobolevSubspace_iff A _).1 v.property
  have hGraph := has_shifted_jacobi_value_iff_high_coefficients A hsphere hk b μ hb
    (show 2 ≤ s + 2 by omega) (u := u.val) (v := v.val) hu
  have hco (i : I) : E (lowerLinkHighSobolevCLM A k (show s ≤ s + 2 by omega) u) i =
      Real.sqrt ((1 + μ i) ^ s) * ⟪(b i).val, lowerLinkJet A (Nat.zero_le (s + 2)) u.val⟫_ℝ := by
    rw [hE, lowerLinkHighSobolevCLM_val, lowerLinkJet_lowerLinkSobolevCLM]
  change has_shifted_jacobi_value A k (show 2 ≤ s + 2 by omega) u.val v.val ↔ _
  rw [hGraph, and_iff_right hv]
  constructor
  · intro h i
    rw [hE, hco, h i]
    ring
  · intro h i
    have hki : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpos : 0 < 1 + μ i := by linarith only [hki, (hb i).1]
    apply mul_left_cancel₀ (Real.sqrt_pos.2 (pow_pos hpos s)).ne'
    have hi := h i
    rw [hE, hco] at hi
    rw [hi, mul_left_comm]

set_option maxHeartbeats 1600000 in
/-- The minimal-link branch, for the effective radial dimension of the
frozen proposition and the link's own angular spectral cutoff. -/
private theorem proposition_4_4_minimalLink_proved (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (l m s : ℕ) (Γ : Set (Vec (l + 1 + m))) :
    proposition_4_4 k n hk hn (.minimalLink l m s Γ) := by
  classical
  intro α hα
  let κ := l + 1
  have hκ : 1 ≤ κ := by omega
  by_cases hModel : ∃ A : LinkAtlas l Γ, is_minimal_cone_link A ∧ ∃ γ, is_spectral_exponent A κ γ
  · obtain ⟨A₀, hMin, τ, hτ⟩ := hModel
    have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using hMin.1.2.1 θ.property
    have hτ_pos : 0 < τ := hτ.1.1
    let gap := τ * (τ + (κ : ℝ))
    have hgap_pos : 0 < gap := mul_pos hτ_pos (add_pos_of_pos_of_nonneg hτ_pos (Nat.cast_nonneg _))
    let γ := superlinearIndicialRoot k gap
    have hγgap : gap = γ * (γ + k) := (superlinearIndicialRoot_spec k hgap_pos).2.symm
    have hτ_eq (A : LinkAtlas l Γ) (r : ℝ) (hr : is_spectral_exponent A κ r) : r = τ :=
      IsLeast.unique ((A.is_spectral_exponent_iff A₀ hsphere κ r).1 hr) hτ
    by_cases hsmall : (α : ℝ) < min 1 γ
    · have hαmin := lt_min_iff.mp hsmall
      have hα₁ : α < 1 := by exact_mod_cast hαmin.1
      obtain ⟨Bnd, Inv, hBnd, hInv, hscale⟩ := exists_uniform_linkHighSobolev_spectral_scale (l := l) hsphere
      let B : ℝ≥0 := ⟨Bnd s, hBnd s⟩
      let Z := 1 + (κ : ℝ) / gap
      have hZ : 0 ≤ Z := add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) hgap_pos.le)
      let D : ℝ≥0 := ⟨Inv s + Inv (s + 1) * Real.sqrt Z + Inv (s + 2) * Z,
        add_nonneg (add_nonneg (hInv s) (mul_nonneg (hInv _) (Real.sqrt_nonneg _)))
          (mul_nonneg (hInv _) hZ)⟩
      obtain ⟨C, hC⟩ := exists_superlinearEstimateAtExponent_of_spectral_coordinates
        k n hα hα₁ hαmin.2 hγgap B D
      refine ⟨C, ?_⟩
      intro A _ r hr
      have heq := hτ_eq A r hr
      subst r
      obtain ⟨I, b, μ, hb, hE⟩ := hscale A κ hκ τ hr
      choose E hcoef hbnd hinv using hE
      let eigen (i : I) := μ i - ((κ : ℝ) - 1)
      have hEigen (i : I) : gap ≤ eigen i := by
        apply (isLeast_shifted_link_eigenvalue hr).2
        refine ⟨μ i, (hb i).1, ⟨(b i).val, (hb i).2, ?_⟩, rfl⟩
        intro hi
        have hzero : b i = 0 := Subtype.ext hi
        have hone := b.orthonormal.norm_eq_one i
        rw [hzero, norm_zero] at hone
        exact zero_ne_one hone
      obtain ⟨R₁, R₂, hR₁, hR₂, hRow₁, hRow₂⟩ :=
        exists_linkHighSobolev_graphRowReconstruction A κ s b μ hgap_pos hEigen E hcoef hinv
      let H (j : ℕ) := ↥(linkHighSobolevSubspace A κ j)
      let L₁ := lowerLinkHighSobolevCLM A κ (show s ≤ s + 1 by omega)
      let L₂ := lowerLinkHighSobolevCLM A κ (show s ≤ s + 2 by omega)
      have hL₂ : Function.Injective L₂ := by
        intro u v huv
        apply Subtype.ext
        exact lowerLinkSobolevCLM_injective A hsphere (show s ≤ s + 2 by omega)
          (congrArg Subtype.val huv)
      have hD₀ : ‖(E s).symm.toContinuousLinearMap‖ ≤ (D : ℝ) := by
        apply (hinv s).trans
        change Inv s ≤ Inv s + Inv (s + 1) * Real.sqrt Z + Inv (s + 2) * Z
        linarith only [mul_nonneg (hInv (s + 1)) (Real.sqrt_nonneg Z), mul_nonneg (hInv (s + 2)) hZ]
      have hD₁ (x : lp (fun _ : I => ℝ) 2) : ‖R₁ x‖ ≤ (D : ℝ) * ‖x‖ := by
        apply (hR₁ x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
        change Inv (s + 1) * Real.sqrt Z ≤ Inv s + Inv (s + 1) * Real.sqrt Z + Inv (s + 2) * Z
        linarith only [hInv s, mul_nonneg (hInv (s + 2)) hZ]
      have hD₂ (x : lp (fun _ : I => ℝ) 2) : ‖R₂ x‖ ≤ (D : ℝ) * ‖x‖ := by
        apply (hR₂ x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
        change Inv (s + 2) * Z ≤ Inv s + Inv (s + 1) * Real.sqrt Z + Inv (s + 2) * Z
        linarith only [hInv s, mul_nonneg (hInv (s + 1)) (Real.sqrt_nonneg Z)]
      have hHigh := @hC I (H s) (H (s + 1)) (H (s + 2))
        (inferInstanceAs (NormedAddCommGroup (H s))) (instNormedSpaceLinkHighSobolevSubspace A)
        (inferInstanceAs (NormedAddCommGroup (H (s + 1)))) (instNormedSpaceLinkHighSobolevSubspace A)
        (inferInstanceAs (NormedAddCommGroup (H (s + 2)))) (instNormedSpaceLinkHighSobolevSubspace A)
        (Function.Embedding.subtype _) eigen
        hEigen (E s) L₁ L₂ R₁ R₂ (fun (u : H (s + 2)) (v : H s) =>
          has_shifted_jacobi_image A κ s u.val v.val)
        (hbnd s) hD₀ hD₁ hD₂ hL₂ hRow₁ hRow₂
        (spectral_weighted_shifted_jacobi_image_iff A hsphere hκ b μ hb (E s) (hcoef s))
      have hImage {u : LinkSobolev A (s + 2)} {v : LinkSobolev A s}
          (hu : is_superlinear_section A κ u) (hJ : has_shifted_jacobi_image A κ s u v) :
          is_superlinear_section A κ v :=
        ((has_shifted_jacobi_value_iff_high_coefficients A hsphere hκ b μ hb
          (show 2 ≤ s + 2 by omega) hu).1 hJ).1
      exact superlinearEstimateAtExponent_linkHigh_to_ambient A κ s k n α C γ hImage hHigh
    · refine ⟨0, ?_⟩
      intro A _ r hr
      have heq := hτ_eq A r hr
      subst r
      intro _ h
      exact (hsmall h).elim
  · refine ⟨0, ?_⟩
    intro A hMin τ hτ
    exact (hModel ⟨A, hMin, τ, hτ⟩).elim

/-- The geometric minimal-cone specialization of Proposition 4.4. -/
theorem proposition_4_4_geometric_proved : proposition_4_4_geometric := by
  intro l m _ _ Γ n s hn _
  exact proposition_4_4_minimalLink_proved (l + 1) n (by omega) hn l m s Γ

end Schauder
