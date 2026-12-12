import Schauder.Geometry.Link.Jacobi.LinkTranslationJacobi
import Schauder.Geometry.Link.Spectral.LinkExceptionalProjectionSpan
import Schauder.Geometry.Link.Spectral.LinkJacobiComplete

/-! The exact eigenspace decomposition of the exceptional angular range. -/

namespace Schauder

open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The exceptional range is the span of the subthreshold Jacobi eigenjets
orthogonal to translations, including the corresponding complement in the
zero eigenspace. -/
theorem exceptionalLinkRange_eq_span_subthreshold_orthogonal_translations
    (A : LinkAtlas l Γ) (k : ℕ) (hk : 2 ≤ k) (hmin : is_minimal_spherical_link A) :
    exceptionalLinkRange A k = (Submodule.span ℝ {v : LinkJetL2 A 0 |
      ∃ ν : ℝ, ν < (k : ℝ) - 1 ∧ v ∈ linkEigenJets A ν ∧
        ∀ w ∈ linkTranslationJets A, ⟪v, w⟫_ℝ = 0} : Set (LinkJetL2 A 0)) := by
  have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hmin.2.1 θ.property
  obtain ⟨m, b, μ, _, hb, hspan⟩ := exists_exceptional_basis_of_dense_eigenjets A hsphere k hk
    (linkTranslationJets_subset_zeroEigenJets A hmin hsphere)
    (linkSobolevSubspace_le_eigenjet_span A hsphere)
  rw [← exceptionalLinkSubspace_coe]
  refine congrArg (fun S : Submodule ℝ (LinkJetL2 A 0) => (S : Set (LinkJetL2 A 0)))
    (le_antisymm ?_ (span_subthreshold_eigenjets_orthogonal_translations_le_exceptionalLinkSubspace
      A hsphere k))
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨μ i, hb i⟩

end Schauder
