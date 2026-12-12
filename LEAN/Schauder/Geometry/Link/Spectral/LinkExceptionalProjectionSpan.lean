import Schauder.Geometry.Link.Spectral.LinkExceptionalFiniteSpan
import Schauder.Geometry.Link.Spectral.LinkExceptionalSubspace
import Schauder.Geometry.Link.Spectral.LinkExceptionalTranslations

/-! Identifying the difference of the two angular projections from a dense eigenfamily. -/

namespace Schauder

open Set
open scoped InnerProductSpace

open private mem_closedSpan_orthogonal from Schauder.Geometry.Link.Spectral.LinkExceptionalEigenjets

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- For a dense family of smooth eigenjets, the exceptional projection has
range equal to the finite span of the subthreshold modes orthogonal to translations.
This includes the complement of the translation fields *inside* the zero eigenspace. -/
theorem exists_exceptional_basis_of_dense_eigenjets (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hk : 2 ≤ k)
    (htranslation : linkTranslationJets A ⊆ linkEigenJets A 0)
    (hdense : linkSobolevSubspace A 0 ≤
      (Submodule.span ℝ {v : LinkJetL2 A 0 | ∃ μ : ℝ, v ∈ linkEigenJets A μ}).topologicalClosure) :
    ∃ (m : ℕ) (b : Fin m → LinkJetL2 A 0) (μ : Fin m → ℝ),
      Orthonormal ℝ b ∧
      (∀ i, μ i < (k : ℝ) - 1 ∧ b i ∈ linkEigenJets A (μ i) ∧
        ∀ w ∈ linkTranslationJets A, ⟪b i, w⟫_ℝ = 0) ∧
      Submodule.span ℝ (range b) = exceptionalLinkSubspace A k := by
  classical
  obtain ⟨m, b, μ, hb, hbEig, hspan⟩ :=
    exists_orthonormal_span_subthreshold_eigenjets_orthogonal_translations A hsphere k
  refine ⟨m, b, μ, hb, hbEig, le_antisymm ?_ ?_⟩
  · rw [hspan]
    exact span_subthreshold_eigenjets_orthogonal_translations_le_exceptionalLinkSubspace A hsphere k
  let V := LinkJetL2 A 0
  let C := Submodule.span ℝ (range b)
  let U := LinearMap.range (linkTranslationJetLinear A hsphere)
  let S := (Submodule.span ℝ (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ) - 1))).topologicalClosure
  let H := superlinearSubspace A k
  let : FiniteDimensional ℝ C := FiniteDimensional.span_of_finite ℝ (finite_range b)
  let : CompleteSpace U := U.isClosed_of_finiteDimensional.completeSpace_coe
  let : CompleteSpace S := (show IsClosed (S : Set V) from isClosed_closure).completeSpace_coe
  let : CompleteSpace H := (show IsClosed (H : Set V) from isClosed_closure).completeSpace_coe
  let D := ContinuousLinearMap.id ℝ V - S.starProjection - H.starProjection
  let P := C.comap D.toLinearMap
  have hclosed : IsClosed (P : Set V) := C.isClosed_of_finiteDimensional.preimage D.continuous
  have hthresh : 0 < (k : ℝ) - 1 := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hU : (U : Set V) = linkTranslationJets A := (linkTranslationJets_eq_range A hsphere).symm
  have hchar (w : V) (ν : ℝ) (hw : w ∈ linkEigenJets A ν) : D w ∈ C := by
    change w - S.starProjection w - H.starProjection w ∈ C
    by_cases hh : (k : ℝ) - 1 < ν
    · have hH : w ∈ H := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ν, hh, hw⟩)
      have hS : w ∈ Sᗮ := mem_closedSpan_orthogonal (fun e he => he.elim
        (fun he => inner_eq_zero_of_mem_linkEigenJets A hsphere (hthresh.trans hh).ne' hw (htranslation he))
        (fun he => inner_eq_zero_of_mem_linkEigenJets A hsphere hh.ne' hw he))
      rw [(S.starProjection_apply_eq_zero_iff).mpr hS,
        Submodule.starProjection_eq_self_iff.mpr hH,
        sub_zero, sub_self]
      exact C.zero_mem
    have hH : H.starProjection w = 0 :=
      superlinearProjection_eq_zero_of_mem_linkEigenJets_of_le A hsphere (le_of_not_gt hh) hw
    rw [hH, sub_zero]
    rcases eq_or_lt_of_le (le_of_not_gt hh) with hν | hν
    · have hwS : w ∈ S := Submodule.le_topologicalClosure _
        (Submodule.subset_span (Or.inr (hν ▸ hw)))
      rw [Submodule.starProjection_eq_self_iff.mpr hwS, sub_self]
      exact C.zero_mem
    let e := U.starProjection w
    have heU : e ∈ U := U.starProjection_apply_mem w
    have heT : e ∈ linkTranslationJets A := hU ▸ heU
    have he : e ∈ linkEigenJets A ν := by
      by_cases hν0 : ν = 0
      · exact hν0.symm ▸ htranslation heT
      · have hwU : w ∈ Uᗮ := by
          intro v hv
          change v ∈ (U : Set V) at hv
          rw [hU] at hv
          exact inner_eq_zero_of_mem_linkEigenJets A hsphere (fun h => hν0 h.symm)
            (htranslation hv) hw
        change U.starProjection w ∈ linkEigenJets A ν
        rw [(U.starProjection_apply_eq_zero_iff).mpr hwU]
        exact zero_mem_linkEigenJets A hsphere ν
    have hres : w - e ∈ linkEigenJets A ν := by
      simpa only [one_smul, neg_smul, sub_eq_add_neg] using
        linear_combination_mem_linkEigenJets A hsphere ν w e hw he 1 (-1)
    have horth (v : V) (hv : v ∈ linkTranslationJets A) : ⟪w - e, v⟫_ℝ = 0 := by
      apply U.starProjection_inner_eq_zero w v
      change v ∈ (U : Set V)
      rwa [hU]
    have hSorth : w - e ∈ Sᗮ := mem_closedSpan_orthogonal (fun v hv => hv.elim (horth v)
      (fun hv => inner_eq_zero_of_mem_linkEigenJets A hsphere hν.ne hres hv))
    have heS : e ∈ S := Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl heT))
    have hSe : S.starProjection w = e := Submodule.eq_starProjection_of_mem_orthogonal heS hSorth
    rw [hSe]
    change w - e ∈ Submodule.span ℝ (range b)
    rw [hspan]
    exact Submodule.subset_span ⟨ν, hν, hres, horth⟩
  have hpre : Submodule.span ℝ {v : V | ∃ μ : ℝ, v ∈ linkEigenJets A μ} ≤ P :=
    Submodule.span_le.mpr fun v ⟨ν, hv⟩ => hchar v ν hv
  intro y hy
  change y ∈ LinearMap.range (D.toLinearMap.comp (linkSobolevSubspace A 0).subtype) at hy
  obtain ⟨x, rfl⟩ := hy
  change D x.val ∈ C
  have hx := hdense x.property
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
  exact closure_minimal hpre hclosed hx

end Schauder
