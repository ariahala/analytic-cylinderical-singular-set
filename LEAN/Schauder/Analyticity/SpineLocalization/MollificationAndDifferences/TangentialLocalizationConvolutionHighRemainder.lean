import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionHigh
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionHighProjection
import Schauder.Estimates.Translation.TranslationJetLinearity

/-! The high angular graph and high-mode condition for the unsmoothed remainder. -/

namespace Schauder.Analyticity

open scoped ContDiff

open private linkHighProjection_sub from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotHigh

variable {l d n s : ℕ} {Γ : Set (Vec d)}

private theorem mem_cylinder_of_kernel_fit {ℓ R S : ℝ} (hℓ : 0 ≤ ℓ) (hfit : ℓ + R ≤ S)
    {p : Point n} (hp : p ∈ cylinder n R) : p ∈ cylinder n S := by
  have hRS : R ≤ S := (le_add_of_nonneg_left hℓ).trans hfit
  exact ⟨⟨hp.1.1, hp.1.2.trans_le hRS⟩, Metric.ball_subset_ball hRS hp.2⟩

/-- Subtracting the tangential average preserves the high-mode condition. -/
theorem is_high_link_section_tangentialRemainder (A : LinkAtlas l Γ) (k : ℕ)
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (K : Vec n → ℝ) (hK : Continuous K)
    {R S : ℝ} (hfit : ℓ + R ≤ S) {u : Point n → LinkSobolev A s}
    (hu : ContinuousOn u (cylinder n S))
    (hhigh : ∀ p ∈ cylinder n S, is_high_link_section A k (u p)) :
    ∀ p ∈ cylinder n R, is_high_link_section A k (u p - tangentialConvolve ℓ K u p) := by
  intro p hp
  have h₁ := hhigh p (mem_cylinder_of_kernel_fit hℓ hfit hp)
  have h₂ := is_high_link_section_tangentialConvolve A k ℓ K hK hfit hu hhigh p hp
  change linkHighProjection A k (lowerLinkJet A (Nat.zero_le s) (u p)) = _ at h₁
  change linkHighProjection A k (lowerLinkJet A (Nat.zero_le s) (tangentialConvolve ℓ K u p)) = _ at h₂
  change linkHighProjection A k (lowerLinkJet A (Nat.zero_le s) (u p - tangentialConvolve ℓ K u p)) = _
  have hLower : lowerLinkJet A (Nat.zero_le s) (u p - tangentialConvolve ℓ K u p) =
      lowerLinkJet A (Nat.zero_le s) (u p) - lowerLinkJet A (Nat.zero_le s) (tangentialConvolve ℓ K u p) := by
    rw [← lowerLinkSobolevCLM_val, map_sub, Submodule.coe_sub,
      lowerLinkSobolevCLM_val, lowerLinkSobolevCLM_val]
  rw [hLower, linkHighProjection_sub, h₁, h₂]

/-- Subtracting the tangential average preserves the high-mode Jacobi equation
in the existing angular graph, with the original lift minus the averaged lift. -/
theorem high_jacobi_equation_tangentialRemainder (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (K : Vec n → ℝ) (hK : ContDiff ℝ 2 K)
    {R S : ℝ} (hfit : ℓ + R ≤ S) (zH fH : Point n → LinkSobolev A s)
    (hq : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n S))
    (hf : ContinuousOn fH (cylinder n S))
    (hEq : ∀ p ∈ cylinder n S, ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) u (p.1⁻¹ • zH p) ∧
      has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
        (p.1 • translationOp k zH p - fH p)) :
    ∀ p ∈ cylinder n R, ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) u
        (p.1⁻¹ • (zH - tangentialConvolve ℓ K zH) p) ∧
      has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
        (p.1 • translationOp k (zH - tangentialConvolve ℓ K zH) p -
          (fH - tangentialConvolve ℓ K fH) p) := by
  let : CompleteSpace (LinkSobolev A s) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
  intro p hp
  have hpS := mem_cylinder_of_kernel_fit hℓ hfit hp
  have hz : ContDiffOn ℝ 2 zH (cylinder n S) := by
    refine (contDiff_fst.contDiffOn.smul hq).congr ?_
    intro x hx
    change zH x = x.1 • (x.1⁻¹ • zH x)
    rw [smul_smul, mul_inv_cancel₀ hx.1.1.ne', one_smul]
  have hzc : ContDiffOn ℝ 2 (tangentialConvolve ℓ K zH) (cylinder n R) :=
    contDiffOn_tangentialConvolve ℓ K hK hfit hz
  have hR : IsOpen (cylinder n R) := isOpen_Ioo.prod Metric.isOpen_ball
  have hS : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
  have hOp := translationOp_sub k zH (tangentialConvolve ℓ K zH)
    (hz.contDiffAt (hS.mem_nhds hpS)) (hzc.contDiffAt (hR.mem_nhds hp))
  obtain ⟨u, huL, huJ⟩ := hEq p hpS
  obtain ⟨v, hvL, hvJ⟩ :=
    high_jacobi_equation_tangentialConvolve A hsphere k ℓ K hK.continuous hfit zH fH hq hf hEq p hp
  refine ⟨u - v, ?_, ?_⟩
  · rw [agrees_at_lower_order_iff, map_sub, (agrees_at_lower_order_iff A _ _ _).mp huL,
      (agrees_at_lower_order_iff A _ _ _).mp hvL]
    change p.1⁻¹ • zH p - p.1⁻¹ • tangentialConvolve ℓ K zH p =
      p.1⁻¹ • (zH p - tangentialConvolve ℓ K zH p)
    rw [smul_sub]
  · have hj := has_jacobi_value_sub A 0 (show 2 ≤ s + 2 by omega) huJ hvJ
    have hImage : (p.1 • translationOp k zH p - fH p) -
        (p.1 • translationOp k (tangentialConvolve ℓ K zH) p - tangentialConvolve ℓ K fH p) =
        p.1 • translationOp k (zH - tangentialConvolve ℓ K zH) p -
          (fH - tangentialConvolve ℓ K fH) p := by
      rw [hOp, Pi.sub_apply, smul_sub]
      abel
    rw [← hImage]
    exact hj

end Schauder.Analyticity
