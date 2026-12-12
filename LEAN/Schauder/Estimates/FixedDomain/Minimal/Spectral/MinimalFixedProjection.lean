import Schauder.Estimates.Exceptional.ExceptionalModeEquation
import Schauder.Estimates.Exceptional.ExceptionalModeSumBounds
import Schauder.Geometry.Link.Spectral.LinkExceptionalBasisTransport
import Schauder.Geometry.Link.Spectral.LinkExceptionalDecomposition

/-! Bounded spectral splitting of the fixed-domain high block. -/

namespace Schauder

open Set
open scoped InnerProductSpace NNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {I : Type*} [Fintype I]

/-- Lift the projection onto a finite angular family by using its smooth jets
in the output Sobolev order. -/
def finiteLinkModeProjection (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (U : I → SmoothNormalSection A) (s : ℕ) :
    LinkSobolev A s →L[ℝ] LinkSobolev A s :=
  ∑ i, (scalarToModeCLM (smoothLinkSobolev A hsphere s (U i))).comp
    (linkModeCoeffCLM A s (smoothLinkSobolev A hsphere 0 (U i)).val)

theorem finiteLinkModeProjection_apply (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (U : I → SmoothNormalSection A) {s : ℕ}
    (u : LinkSobolev A s) :
    finiteLinkModeProjection A hsphere U s u =
      ∑ i, linkModeCoeff A u (smoothLinkSobolev A hsphere 0 (U i)).val •
        smoothLinkSobolev A hsphere s (U i) := by
  simp [finiteLinkModeProjection, linkModeCoeffCLM_apply]

theorem norm_finiteLinkModeProjection_le (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (U : I → SmoothNormalSection A) (s : ℕ)
    (hb : Orthonormal ℝ (fun i => (smoothLinkSobolev A hsphere 0 (U i)).val)) :
    ‖finiteLinkModeProjection A hsphere U s‖ ≤ ∑ i, ‖smoothLinkSobolev A hsphere s (U i)‖ := by
  let F (i : I) : LinkSobolev A s →L[ℝ] LinkSobolev A s :=
    (scalarToModeCLM (smoothLinkSobolev A hsphere s (U i))).comp
      (linkModeCoeffCLM A s (smoothLinkSobolev A hsphere 0 (U i)).val)
  change ‖∑ i, F i‖ ≤ _
  refine (norm_sum_le Finset.univ F).trans (Finset.sum_le_sum fun i _ => ?_)
  let L := linkModeCoeffCLM A s (smoothLinkSobolev A hsphere 0 (U i)).val
  let W := smoothLinkSobolev A hsphere s (U i)
  have hL : ‖L‖ ≤ 1 :=
    (norm_linkModeCoeffCLM_le A s _).trans_eq (hb.norm_eq_one i)
  calc
    ‖(scalarToModeCLM W).comp L‖ ≤ ‖scalarToModeCLM W‖ * ‖L‖ :=
      (scalarToModeCLM W).opNorm_comp_le L
    _ ≤ ‖W‖ * 1 :=
      mul_le_mul (norm_scalarToModeCLM_le W) hL (norm_nonneg L) (norm_nonneg W)
    _ = ‖W‖ := mul_one _

theorem lowerLinkSobolevCLM_finiteLinkModeProjection (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (U : I → SmoothNormalSection A)
    {r s : ℕ} (h : r ≤ s) (u : LinkSobolev A s) :
    lowerLinkSobolevCLM A h (finiteLinkModeProjection A hsphere U s u) =
      finiteLinkModeProjection A hsphere U r (lowerLinkSobolevCLM A h u) := by
  rw [finiteLinkModeProjection_apply, finiteLinkModeProjection_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, lowerLinkSobolevCLM_smoothLinkSobolev, linkModeCoeff, linkModeCoeff,
    lowerLinkJet_lowerLinkSobolevCLM]

theorem lowerLinkJet_zero_finiteLinkModeProjection (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (U : I → SmoothNormalSection A)
    {s : ℕ} (u : LinkSobolev A s) :
    lowerLinkJet A (Nat.zero_le s) (finiteLinkModeProjection A hsphere U s u) =
      ∑ i, linkModeCoeff A u (smoothLinkSobolev A hsphere 0 (U i)).val •
        (smoothLinkSobolev A hsphere 0 (U i)).val := by
  rw [finiteLinkModeProjection_apply, ← lowerLinkSobolevCLM_val, map_sum]
  simp only [map_smul, lowerLinkSobolevCLM_smoothLinkSobolev, Submodule.coe_sum, Submodule.coe_smul]

/-- The smooth representative of a geometrically high field splits into
its exceptional and superlinear parts, with the same projections in
the order-zero angular inner product. -/
theorem finiteLinkModeProjection_splits_high (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (U : I → SmoothNormalSection A)
    (μ : I → ℝ) (hμ : ∀ i, μ i < (k : ℝ) - 1)
    (hU : ∀ i, satisfies_link_eigen_equation A (μ i) (U i))
    (hb : Orthonormal ℝ (fun i => (smoothLinkSobolev A hsphere 0 (U i)).val))
    (hspan : (Submodule.span ℝ (range fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) :
      Set (LinkJetL2 A 0)) = exceptionalLinkRange A k)
    {s : ℕ} (u : LinkSobolev A s)
    (hu : linkHighProjection A k (lowerLinkJet A (Nat.zero_le s) u) =
      lowerLinkJet A (Nat.zero_le s) u) :
    let P := finiteLinkModeProjection A hsphere U s
    lowerLinkJet A (Nat.zero_le s) (P u) ∈ exceptionalLinkRange A k ∧
      is_superlinear_section A k (u - P u) := by
  classical
  let V := LinkJetL2 A 0
  let b (i : I) : V := (smoothLinkSobolev A hsphere 0 (U i)).val
  let v := lowerLinkJet A (Nat.zero_le s) u
  let e := v - superlinearProjection A k v
  have he : e ∈ exceptionalLinkRange A k := by
    refine ⟨lowerLinkSobolevCLM A (Nat.zero_le s) u, ?_⟩
    change linkHighProjection A k (lowerLinkSobolevCLM A (Nat.zero_le s) u).val -
      superlinearProjection A k (lowerLinkSobolevCLM A (Nat.zero_le s) u).val = e
    rw [lowerLinkSobolevCLM_val, hu]
  have hes : e ∈ Submodule.span ℝ (range b) := by
    change e ∈ (Submodule.span ℝ (range b) : Set V)
    rw [hspan]
    exact he
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hes
  have horth (i : I) : ⟪superlinearProjection A k v, b i⟫_ℝ = 0 := by
    let S := superlinearSubspace A k
    let : CompleteSpace S :=
      (isClosed_closure : IsClosed (S : Set V)).completeSpace_coe
    have hzero : S.starProjection (b i) = 0 :=
      superlinearProjection_eq_zero_of_mem_linkEigenJets_of_le A hsphere (hμ i).le
        ⟨U i, hU i, ae_smoothLinkSobolev A hsphere (U i)⟩
    exact Submodule.inner_right_of_mem_orthogonal (S.starProjection_apply_mem v)
      (S.starProjection_apply_eq_zero_iff.mp hzero)
  have hc (i : I) : linkModeCoeff A u (b i) = a i := by
    have hinner := hb.inner_left_fintype a i
    change ⟪∑ j, a j • b j, b i⟫_ℝ = star (a i) at hinner
    rw [ha, show e = v - superlinearProjection A k v from rfl,
      inner_sub_left, horth, sub_zero] at hinner
    exact hinner
  have hl : lowerLinkJet A (Nat.zero_le s) (finiteLinkModeProjection A hsphere U s u) = e := by
    rw [lowerLinkJet_zero_finiteLinkModeProjection]
    change (∑ i, linkModeCoeff A u (b i) • b i) = e
    simp_rw [hc]
    exact ha
  refine ⟨hl.symm ▸ he, (is_superlinear_section_iff _).2 ?_⟩
  rw [← lowerLinkSobolevCLM_val, map_sub, Submodule.coe_sub,
    lowerLinkSobolevCLM_val, lowerLinkSobolevCLM_val, hl]
  change v - (v - superlinearProjection A k v) ∈ superlinearSubspace A k
  rw [sub_sub_cancel]
  unfold superlinearProjection
  exact Subtype.property _

/-- Projection off the translation and threshold fields respects real scalars. -/
theorem linkHighProjection_smul (A : LinkAtlas l Γ) (k : ℕ) (c : ℝ)
    (v : LinkJetL2 A 0) : linkHighProjection A k (c • v) = c • linkHighProjection A k v := by
  let S := (Submodule.span ℝ (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ) - 1))).topologicalClosure
  let : CompleteSpace S := (isClosed_closure : IsClosed (S : Set (LinkJetL2 A 0))).completeSpace_coe
  change c • v - S.starProjection (c • v) = c • (v - S.starProjection v)
  rw [map_smul, smul_sub]

end

end Schauder
