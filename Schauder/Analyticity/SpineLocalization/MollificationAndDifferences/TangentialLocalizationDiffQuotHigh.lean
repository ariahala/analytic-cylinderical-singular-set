import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotOperators
import Schauder.Estimates.FixedDomain.Minimal.Spectral.MinimalFixedJacobiSplit
import Schauder.MinimalFixedEstimate

/-!
# Tangential difference quotients of the high-mode Jacobi equation
-/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace

private theorem ae_linkJetComponent_smul {l d s j : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (h : j ≤ s) (c : ℝ) (u : LinkSobolev A s)
    (i : Fin A.count) (a : Fin j → Fin d) :
    ∀ᵐ p ∂(volume : Measure (Vec l)), (linkJetComponent A (c • u) j h i a) p =
      c • (linkJetComponent A u j h i a) p :=
  Lp.coeFn_smul _ _

private theorem has_jacobi_value_zero_smul {l d r s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hr : 2 ≤ r) (c : ℝ) {u : LinkSobolev A r}
    {v : LinkSobolev A s} (h : has_jacobi_value A 0 hr u v) :
    has_jacobi_value A 0 hr (c • u) (c • v) := by
  intro i
  have h₂ := ae_all_iff.mpr
    (fun a : Fin d => ae_linkJetComponent_smul A hr c u i (fun _ => a))
  filter_upwards [h i, h₂, ae_linkJetComponent_smul A (Nat.zero_le r) c u i Fin.elim0,
    ae_linkJetComponent_smul A (Nat.zero_le s) c v i Fin.elim0] with p hu h₂ h₀ hv
  intro hp
  dsimp only at hu ⊢
  rw [hv, hu hp, h₀]
  simp only [h₂, inner_smul_right, ← smul_smul, ← Finset.smul_sum, zero_smul, sub_zero,
    smul_neg, smul_sub]

/-- The high-mode Jacobi equation keeps its pointwise angular Sobolev lift
after taking a tangential difference quotient. -/
theorem high_jacobi_equation_tangentialDiffQuot
    {l d n s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (k : ℕ)
    {t R S : ℝ} (v : Vec n) (hfit : ‖t • v‖ + R ≤ S)
    (zH fH : Point n → LinkSobolev A s)
    (hq : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n S))
    (hEq : ∀ p ∈ cylinder n S, ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) u (p.1⁻¹ • zH p) ∧
      has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
        (p.1 • translationOp k zH p - fH p)) :
    ∀ p ∈ cylinder n R, ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) u
        (p.1⁻¹ • tangentialDiffQuot t v zH p) ∧
      has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
        (p.1 • translationOp k (tangentialDiffQuot t v zH) p - tangentialDiffQuot t v fH p) := by
  intro p hp
  let T := spineRescale (t • v) 1
  have hRS : R ≤ S := (le_add_of_nonneg_left (norm_nonneg (t • v))).trans hfit
  have hpS : p ∈ cylinder n S :=
    ⟨⟨hp.1.1, hp.1.2.trans_le hRS⟩, Metric.ball_subset_ball hRS hp.2⟩
  have hTp : T p ∈ cylinder n S :=
    mapsTo_spineRescale_cylinder (t • v) zero_lt_one (by simpa only [one_mul] using hfit) hp
  have hRad : (T p).1 = p.1 := by simp only [T, spineRescale, one_mul]
  have hz : ContDiffOn ℝ 2 zH (cylinder n S) := by
    refine (contDiff_fst.contDiffOn.smul hq).congr ?_
    intro x hx
    change zH x = x.1 • (x.1⁻¹ • zH x)
    rw [smul_smul, mul_inv_cancel₀ hx.1.1.ne', one_smul]
  have hOpen : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
  have hop := translationOp_tangentialDiffQuot k t v
    (hz.contDiffAt (hOpen.mem_nhds hpS)) (hz.contDiffAt (hOpen.mem_nhds hTp))
  obtain ⟨u, huL, hu⟩ := hEq p hpS
  obtain ⟨uT, huTL, huT⟩ := hEq (T p) hTp
  refine ⟨t⁻¹ • (uT - u), ?_, ?_⟩
  · rw [agrees_at_lower_order_iff, map_smul, map_sub, (agrees_at_lower_order_iff A _ _ _).mp huTL,
      (agrees_at_lower_order_iff A _ _ _).mp huL]
    change t⁻¹ • ((T p).1⁻¹ • zH (T p) - p.1⁻¹ • zH p) =
      p.1⁻¹ • (t⁻¹ • (zH (T p) - zH p))
    rw [hRad, ← smul_sub, smul_comm t⁻¹ (p.1⁻¹)]
  · have hJ := has_jacobi_value_zero_smul A (show 2 ≤ s + 2 by omega) t⁻¹
      (has_jacobi_value_sub A 0 (show 2 ≤ s + 2 by omega) huT hu)
    have hImage : t⁻¹ • (((T p).1 • translationOp k zH (T p) - fH (T p)) -
        (p.1 • translationOp k zH p - fH p)) =
        p.1 • translationOp k (tangentialDiffQuot t v zH) p - tangentialDiffQuot t v fH p := by
      rw [hop]
      change t⁻¹ • (((T p).1 • translationOp k zH (T p) - fH (T p)) -
          (p.1 • translationOp k zH p - fH p)) =
        p.1 • (t⁻¹ • (translationOp k zH (T p) - translationOp k zH p)) -
          t⁻¹ • (fH (T p) - fH p)
      rw [hRad, smul_comm p.1 t⁻¹]
      simp only [smul_sub]
      abel
    rw [← hImage]
    exact hJ

private theorem linkHighProjection_sub {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (k : ℕ) (u w : LinkJetL2 A 0) :
    linkHighProjection A k (u - w) = linkHighProjection A k u - linkHighProjection A k w := by
  let S := (Submodule.span ℝ (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ) - 1))).topologicalClosure
  let : CompleteSpace S := (isClosed_closure : IsClosed (S : Set (LinkJetL2 A 0))).completeSpace_coe
  change u - w - S.starProjection (u - w) =
    (u - S.starProjection u) - (w - S.starProjection w)
  rw [map_sub]
  abel

/-- Taking a tangential difference quotient preserves the high-mode projection
condition on a cylinder where the shifted and unshifted values are defined. -/
theorem is_high_link_section_tangentialDiffQuot
    {l d n s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (k : ℕ)
    {t R S : ℝ} (v : Vec n) (hfit : ‖t • v‖ + R ≤ S)
    {u : Point n → LinkSobolev A s}
    (h : ∀ p ∈ cylinder n S, is_high_link_section A k (u p)) :
    ∀ p ∈ cylinder n R, is_high_link_section A k (tangentialDiffQuot t v u p) := by
  intro p hp
  let T := spineRescale (t • v) 1
  have hRS : R ≤ S := (le_add_of_nonneg_left (norm_nonneg (t • v))).trans hfit
  have hpS : p ∈ cylinder n S :=
    ⟨⟨hp.1.1, hp.1.2.trans_le hRS⟩, Metric.ball_subset_ball hRS hp.2⟩
  have hTp : T p ∈ cylinder n S :=
    mapsTo_spineRescale_cylinder (t • v) zero_lt_one (by simpa only [one_mul] using hfit) hp
  have h₀ := h p hpS
  have h₁ := h (T p) hTp
  change linkHighProjection A k (lowerLinkJet A (Nat.zero_le s) (u p)) = _ at h₀
  change linkHighProjection A k (lowerLinkJet A (Nat.zero_le s) (u (T p))) = _ at h₁
  change linkHighProjection A k
    (lowerLinkJet A (Nat.zero_le s) (tangentialDiffQuot t v u p)) = _
  have hLower : lowerLinkJet A (Nat.zero_le s) (tangentialDiffQuot t v u p) =
      t⁻¹ • (lowerLinkJet A (Nat.zero_le s) (u (T p)) - lowerLinkJet A (Nat.zero_le s) (u p)) := by
    change lowerLinkJet A (Nat.zero_le s) (t⁻¹ • (u (T p) - u p)) = _
    rw [← lowerLinkSobolevCLM_val, map_smul, map_sub, Submodule.coe_smul, Submodule.coe_sub,
      lowerLinkSobolevCLM_val, lowerLinkSobolevCLM_val]
  rw [hLower, linkHighProjection_smul, linkHighProjection_sub, h₁, h₀]

end Schauder.Analyticity
