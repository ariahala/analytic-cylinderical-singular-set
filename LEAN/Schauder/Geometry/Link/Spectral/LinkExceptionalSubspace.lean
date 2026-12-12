import Schauder.Geometry.Link.Spectral.LinkExceptionalEigenjets

/-! The linear range of the exceptional projection difference. -/

namespace Schauder

open Set
open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The exceptional range as a real subspace of the angular order-zero jet space. -/
noncomputable def exceptionalLinkSubspace (A : LinkAtlas l Γ) (k : ℕ) :
    Submodule ℝ (LinkJetL2 A 0) := by
  let S := (Submodule.span ℝ
    (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ) - 1))).topologicalClosure
  let H := superlinearSubspace A k
  have hS : IsClosed (S : Set (LinkJetL2 A 0)) := isClosed_closure
  have hH : IsClosed (H : Set (LinkJetL2 A 0)) := isClosed_closure
  letI : CompleteSpace S := hS.completeSpace_coe
  letI : CompleteSpace H := hH.completeSpace_coe
  exact LinearMap.range (((ContinuousLinearMap.id ℝ (LinkJetL2 A 0) -
    S.starProjection - H.starProjection).toLinearMap).comp (linkSobolevSubspace A 0).subtype)

/-- The subspace carrier is exactly the range used in the exceptional estimate. -/
theorem exceptionalLinkSubspace_coe (A : LinkAtlas l Γ) (k : ℕ) :
    (exceptionalLinkSubspace A k : Set (LinkJetL2 A 0)) = exceptionalLinkRange A k := by
  rfl

/-- The span of the subthreshold eigensections orthogonal to translations
is contained in the exceptional range. -/
theorem span_subthreshold_eigenjets_orthogonal_translations_le_exceptionalLinkSubspace
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    Submodule.span ℝ {v : LinkJetL2 A 0 |
      ∃ μ : ℝ, μ < (k : ℝ) - 1 ∧ v ∈ linkEigenJets A μ ∧
        ∀ w ∈ linkTranslationJets A, ⟪v, w⟫_ℝ = 0} ≤ exceptionalLinkSubspace A k := by
  apply Submodule.span_le.mpr
  rintro v ⟨μ, hμ, hv, hT⟩
  rw [exceptionalLinkSubspace_coe]
  exact mem_exceptionalLinkRange_of_mem_linkEigenJets_of_lt A hsphere hμ hv hT

end Schauder
