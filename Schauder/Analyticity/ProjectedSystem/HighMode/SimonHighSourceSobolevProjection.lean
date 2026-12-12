import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiHighRange
import Schauder.Analysis.Holder.CylinderHolderContraction
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestrictionInjective

/-! # The physical high projection in angular Sobolev norms -/

namespace Schauder.Analyticity

open scoped ENNReal NNReal InnerProductSpace

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)}

open private exists_smooth_of_mem_modelLowSpace from
  Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiHighRange

/-- The physical projection off translations and degree-one modes acts boundedly at
every angular Sobolev order. Its norm bounds its action on the cylinder Hölder norm. -/
theorem exists_linkHighSobolevPhysicalProjection (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (k s : ℕ) :
    ∃ P : LinkSobolev A s →L[ℝ] LinkSobolev A s,
      (∀ u, lowerLinkJet A (Nat.zero_le s) (P u) =
        linkHighProjection A k (lowerLinkJet A (Nat.zero_le s) u)) ∧
      (∀ u, is_high_link_section A k (P u)) ∧
      (∀ u, is_high_link_section A k u → P u = u) ∧
      ∀ (α : ℝ≥0) (R : ℝ) (u : Point n → LinkSobolev A s),
        cylHolder α R (P ∘ u) ≤ (‖P‖₊ : ℝ≥0∞) * cylHolder α R u := by
  classical
  let S := simonModelLowSpace A k
  let T := LinearMap.range (linkTranslationJetLinear A hs)
  let B := linkDegreeOneSubspace A k
  let _ : FiniteDimensional ℝ B := finiteDimensional_linkDegreeOneSubspace A hs k
  have hS : S = T ⊔ B := by
    change (Submodule.span ℝ (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ) - 1))).topologicalClosure =
      T ⊔ B
    rw [linkTranslationJets_eq_range A hs, ← coe_linkDegreeOneSubspace_eq_linkEigenJets A hs k,
      Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
    exact (T ⊔ B).topologicalClosure_eq_self
  let _ : FiniteDimensional ℝ S := by rw [hS]; infer_instance
  let _ : CompleteSpace S := (isClosed_closure : IsClosed (S : Set (LinkJetL2 A 0))).completeSpace_coe
  let b := Module.finBasis ℝ S
  choose η hη using fun j => exists_smooth_of_mem_modelLowSpace (hs := hs) (b j : LinkJetL2 A 0)
    (b j).property
  let L : S →ₗ[ℝ] LinkSobolev A s := (b.constr ℝ) fun j => smoothLinkSobolev A hs s (η j)
  let lower : LinkSobolev A s →L[ℝ] LinkJetL2 A 0 :=
    (linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s))
  have hlower (u : LinkSobolev A s) : lower u = lowerLinkJet A (Nat.zero_le s) u :=
    lowerLinkSobolevCLM_val A (Nat.zero_le s) u
  have hL : lower.toLinearMap.comp L = S.subtype := by
    apply b.ext
    intro j
    change lower (L (b j)) = _
    rw [show L (b j) = smoothLinkSobolev A hs s (η j) from b.constr_basis ℝ _ j,
      hlower, lowerLinkJet_smoothLinkSobolev, hη]
    rfl
  let P := ContinuousLinearMap.id ℝ (LinkSobolev A s) -
    L.toContinuousLinearMap.comp (S.orthogonalProjectionOnto.comp lower)
  have hP (u : LinkSobolev A s) : lowerLinkJet A (Nat.zero_le s) (P u) =
      linkHighProjection A k (lowerLinkJet A (Nat.zero_le s) u) := by
    rw [← hlower (P u), ← hlower u]
    change lower (u - L (S.orthogonalProjectionOnto (lower u))) =
      lower u - (S.orthogonalProjectionOnto (lower u)).val
    rw [map_sub]
    exact congrArg (lower u - ·) (LinearMap.congr_fun hL _)
  refine ⟨P, hP, ?_, ?_, fun α R u => cylHolder_comp_clm_le P le_rfl α R u⟩
  · intro u
    have hhigh := S.sub_starProjection_mem_orthogonal (lowerLinkJet A (Nat.zero_le s) u)
    change linkHighProjection A k (lowerLinkJet A (Nat.zero_le s) u) ∈ Sᗮ at hhigh
    rw [is_high_link_section, hP]
    exact (simonModel_high_iff_orthogonal A _).mpr hhigh
  · intro u hu
    apply lowerLinkSobolevCLM_injective A hs (Nat.zero_le s)
    apply Subtype.ext
    rw [lowerLinkSobolevCLM_val, lowerLinkSobolevCLM_val, hP]
    exact hu

end
end Schauder.Analyticity
