import Schauder.ExceptionalEstimate
import Schauder.Geometry.Link.Jacobi.LinkJacobiEigenOrthogonality
import Schauder.Geometry.Link.Sobolev.LinkSmoothSobolevRealization

/-! Smooth eigenjets and the exceptional projection on a spherical link. -/

namespace Schauder

open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem mem_closedSpan_orthogonal {A : LinkAtlas l Γ} {s : Set (LinkJetL2 A 0)}
    {v : LinkJetL2 A 0} (h : ∀ w ∈ s, ⟪v, w⟫_ℝ = 0) :
    v ∈ (Submodule.span ℝ s).topologicalClosureᗮ := by
  rw [Submodule.orthogonal_closure]
  have hle : Submodule.span ℝ s ≤ (ℝ ∙ v)ᗮ :=
    Submodule.span_le.mpr fun w hw =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (h w hw)
  exact Submodule.orthogonal_le hle
    ((Submodule.le_orthogonal_orthogonal (ℝ ∙ v)) (Submodule.mem_span_singleton_self v))

/-- The superlinear projection annihilates eigenjets at and below the threshold. -/
theorem superlinearProjection_eq_zero_of_mem_linkEigenJets_of_le
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} {μ : ℝ}
    (hμ : μ ≤ (k : ℝ) - 1) {v : LinkJetL2 A 0} (hv : v ∈ linkEigenJets A μ) :
    superlinearProjection A k v = 0 := by
  have horth : v ∈ (superlinearSubspace A k)ᗮ :=
    mem_closedSpan_orthogonal (fun w ⟨ν, hν, hw⟩ =>
      inner_eq_zero_of_mem_linkEigenJets A hsphere (ne_of_lt (hμ.trans_lt hν)) hv hw)
  have hS : IsClosed (superlinearSubspace A k : Set (LinkJetL2 A 0)) := isClosed_closure
  let _ : CompleteSpace (superlinearSubspace A k) := hS.completeSpace_coe
  change (superlinearSubspace A k).starProjection v = 0
  rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal horth]
  rfl

/-- A subthreshold eigenjet orthogonal to every translation jet belongs to the
exceptional range. In particular this applies at eigenvalue zero for `k ≥ 2`. -/
theorem mem_exceptionalLinkRange_of_mem_linkEigenJets_of_lt
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} {μ : ℝ}
    (hμ : μ < (k : ℝ) - 1) {v : LinkJetL2 A 0} (hv : v ∈ linkEigenJets A μ)
    (htranslation : ∀ w ∈ linkTranslationJets A, ⟪v, w⟫_ℝ = 0) :
    v ∈ exceptionalLinkRange A k := by
  let S := (Submodule.span ℝ
    (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ) - 1))).topologicalClosure
  have horth : v ∈ Sᗮ := mem_closedSpan_orthogonal (fun w hw =>
    hw.elim (htranslation w) (fun hw' =>
      inner_eq_zero_of_mem_linkEigenJets A hsphere hμ.ne hv hw'))
  have hhigh : linkHighProjection A k v = v := by
    have hS : IsClosed (S : Set (LinkJetL2 A 0)) := isClosed_closure
    let _ : CompleteSpace S := hS.completeSpace_coe
    change v - S.starProjection v = v
    rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal horth]
    exact sub_zero v
  have hzero := superlinearProjection_eq_zero_of_mem_linkEigenJets_of_le A hsphere hμ.le hv
  obtain ⟨u, _, hrep⟩ := hv
  refine ⟨smoothLinkSobolev A hsphere 0 u, ?_⟩
  change linkHighProjection A k (smoothLinkSobolev A hsphere 0 u).val -
    superlinearProjection A k (smoothLinkSobolev A hsphere 0 u).val = v
  rw [smoothLinkSobolev_eq_of_ae A hsphere u hrep, hhigh, hzero, sub_zero]

/-- The exceptional range is orthogonal to the entire degree-one eigenspace. -/
theorem inner_eq_zero_of_mem_exceptionalLinkRange_of_mem_thresholdEigenJets
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ}
    {v w : LinkJetL2 A 0} (hv : v ∈ exceptionalLinkRange A k)
    (hw : w ∈ linkEigenJets A ((k : ℝ) - 1)) : ⟪w, v⟫_ℝ = 0 := by
  let S := (Submodule.span ℝ
    (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ) - 1))).topologicalClosure
  have hwS : w ∈ S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_union_right _ hw))
  have hS : IsClosed (S : Set (LinkJetL2 A 0)) := isClosed_closure
  let _ : CompleteSpace S := hS.completeSpace_coe
  have hwHigh : w ∈ (superlinearSubspace A k)ᗮ :=
    mem_closedSpan_orthogonal (fun e ⟨μ, hμ, he⟩ =>
      inner_eq_zero_of_mem_linkEigenJets A hsphere hμ.ne hw he)
  obtain ⟨x, rfl⟩ := hv
  have hhigh : linkHighProjection A k x.val ∈ Sᗮ := by
    change x.val - S.starProjection x.val ∈ Sᗮ
    exact S.sub_starProjection_mem_orthogonal x.val
  have hsuper : superlinearProjection A k x.val ∈ superlinearSubspace A k := by
    unfold superlinearProjection
    exact Subtype.property _
  rw [inner_sub_right, Submodule.inner_right_of_mem_orthogonal hwS hhigh,
    Submodule.inner_left_of_mem_orthogonal hsuper hwHigh, sub_zero]


/-- Every zero eigenjet orthogonal to ambient translations survives the
exceptional projection for a cone of dimension at least two. -/
theorem mem_exceptionalLinkRange_of_zeroEigenJet_orthogonal_translations
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} (hk : 2 ≤ k)
    {v : LinkJetL2 A 0} (hv : v ∈ linkEigenJets A 0)
    (htranslation : ∀ w ∈ linkTranslationJets A, ⟪v, w⟫_ℝ = 0) :
    v ∈ exceptionalLinkRange A k := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact mem_exceptionalLinkRange_of_mem_linkEigenJets_of_lt A hsphere
    (by linarith only [hk']) hv htranslation

/-- An eigenjet in the exceptional range at the degree-one threshold is zero. -/
theorem eq_zero_of_mem_exceptionalLinkRange_of_mem_thresholdEigenJets
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ}
    {v : LinkJetL2 A 0} (hv : v ∈ exceptionalLinkRange A k)
    (he : v ∈ linkEigenJets A ((k : ℝ) - 1)) : v = 0 :=
  inner_self_eq_zero.mp
    (inner_eq_zero_of_mem_exceptionalLinkRange_of_mem_thresholdEigenJets A hsphere hv he)

end Schauder
