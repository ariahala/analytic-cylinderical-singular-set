import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiGreen
import Schauder.Geometry.Link.Spectral.LinkExceptionalLocalRellich

/-! # The high component of the model Jacobi operator stays in the high subspace -/

namespace Schauder.Analyticity
open Set
open scoped ContDiff InnerProductSpace

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {K : Set (Point n)}

open private testHeightL2_contDiff from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiGreen
open private jet_addScaledSection from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAngularIndex

private theorem dirDeriv_mem_closedSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Submodule ℝ E) [CompleteSpace S]
    (f : Point n → E) (hf : Differentiable ℝ f) (hm : ∀ p, f p ∈ S)
    (e p : Point n) : dirDeriv e f p ∈ S := by
  have hfix : S.starProjection ∘ f = f := funext fun q => Submodule.starProjection_eq_self_iff.mpr (hm q)
  have h := S.starProjection.fderiv_comp_left (hf p)
  rw [hfix] at h
  exact Submodule.starProjection_eq_self_iff.mp
    (congrArg (fun D : Point n →L[ℝ] E => D e) h).symm

private theorem translationOp_mem_closedSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Submodule ℝ E) [CompleteSpace S]
    (f : Point n → E) (hf : ContDiff ℝ 2 f) (hm : ∀ p, f p ∈ S)
    (p : Point n) : translationOp k f p ∈ S := by
  have hfirst (e q : Point n) : dirDeriv e f q ∈ S :=
    dirDeriv_mem_closedSubspace S f (hf.differentiable (by norm_num)) hm e q
  have hsecond (e : Point n) : dirDeriv e (dirDeriv e f) p ∈ S := by
    have hd : ContDiff ℝ 1 (dirDeriv e f) := (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact dirDeriv_mem_closedSubspace S _ (hd.differentiable one_ne_zero) (hfirst e) e p
  exact S.add_mem (S.add_mem (hsecond _) (S.smul_mem _ (hfirst _ _)))
    (Submodule.sum_mem S (fun i _ => hsecond (tangentDir i)))

/-- The model complementary operator preserves both the geometric angular
Hilbert space and its high-mode constraint. -/
theorem simonCompactJacobiTest_highOperator_mem
    (hmin : is_minimal_spherical_link A) (u : SimonCompactJacobiTest A hs k K) (p : Point n) :
    let H := fun q => (smoothLinkSobolev A hs 0 (u.height q)).val
    let J := (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (u.height p))).val
    translationOp k H p - (p.1^2)⁻¹ • J ∈
      linkSobolevSubspace A 0 ⊓ (simonModelLowSpace A k)ᗮ := by
  intro H J
  let S := (simonModelLowSpace A k)ᗮ
  let _ : CompleteSpace S := (simonModelLowSpace A k).isClosed_orthogonal.completeSpace_coe
  let _ : CompleteSpace (linkSobolevSubspace A 0) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A 0 : Set (LinkJetL2 A 0))).completeSpace_coe
  have hfix (q : Point n) : linkHighProjection A k (H q) = H q := by
    simpa only [is_high_link_section, lowerLinkJet_smoothLinkSobolev] using u.high q
  have hHi (q : Point n) : H q ∈ S := (simonModel_high_iff_orthogonal A _).mp (hfix q)
  have hJi : J ∈ S := (simonModel_high_iff_orthogonal A _).mp
    (simonNegativeLinkJacobi_high A hs hmin _ (hfix p))
  have hH := testHeightL2_contDiff A hs u 2
  exact ⟨(linkSobolevSubspace A 0).sub_mem
      (translationOp_mem_closedSubspace (linkSobolevSubspace A 0) H hH
        (fun q => (smoothLinkSobolev A hs 0 (u.height q)).property) p)
      ((linkSobolevSubspace A 0).smul_mem _ (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (u.height p))).property),
    S.sub_mem (translationOp_mem_closedSubspace S H hH hHi p) (S.smul_mem _ hJi)⟩

omit [CompactSpace Γ] in
private theorem exists_smooth_of_mem_modelLowSpace (x : LinkJetL2 A 0)
    (hx : x ∈ simonModelLowSpace A k) :
    ∃ u : SmoothNormalSection A, (smoothLinkSobolev A hs 0 u).val = x := by
  let T := LinearMap.range (linkTranslationJetLinear A hs)
  let B := linkDegreeOneSubspace A k
  let _ : FiniteDimensional ℝ B := finiteDimensional_linkDegreeOneSubspace A hs k
  have he : simonModelLowSpace A k = T ⊔ B := by
    change (Submodule.span ℝ (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ) - 1))).topologicalClosure =
      T ⊔ B
    rw [linkTranslationJets_eq_range A hs, ← coe_linkDegreeOneSubspace_eq_linkEigenJets A hs k,
      Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
    exact (T ⊔ B).topologicalClosure_eq_self
  rw [he] at hx
  obtain ⟨a, ⟨w, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  let u := linkTranslationSection A hs w
  let η := simonModelDegreeOneSection A hs (⟨b,hb⟩ : linkDegreeOneSubspace A k)
  refine ⟨simonTestHeightCombination A u η 1, ?_⟩
  rw [simonTestHeightCombination, jet_addScaledSection, one_smul, simonModelDegreeOneSection_jet]
  rfl

omit [CompactSpace Γ] in
/-- Smooth high test sections determine a vector in the geometric L² high
space. Projecting out the low part of any smooth section preserves smoothness
because the low space consists of the translation and degree-one modes. -/
theorem eq_zero_of_simonHighPairings {x : LinkJetL2 A 0}
    (hx : x ∈ linkSobolevSubspace A 0 ⊓ (simonModelLowSpace A k)ᗮ)
    (hpair : ∀ u : SmoothNormalSection A,
      is_high_link_section A k (smoothLinkSobolev A hs 0 u) →
      ⟪x, (smoothLinkSobolev A hs 0 u).val⟫_ℝ = 0) : x = 0 := by
  let S := simonModelLowSpace A k
  let _ : CompleteSpace S := (isClosed_closure : IsClosed (S : Set (LinkJetL2 A 0))).completeSpace_coe
  have hall (u : SmoothNormalSection A) : ⟪x, (smoothLinkSobolev A hs 0 u).val⟫_ℝ = 0 := by
    let z := (smoothLinkSobolev A hs 0 u).val
    let low := S.starProjection z
    have hlow : low ∈ S := S.starProjection_apply_mem z
    obtain ⟨η, hη⟩ := exists_smooth_of_mem_modelLowSpace (hs := hs) low hlow
    let high := simonTestHeightCombination A u η (-1)
    have hhigh : (smoothLinkSobolev A hs 0 high).val = z - low := by
      simp only [high, simonTestHeightCombination, jet_addScaledSection, hη, neg_one_smul, sub_eq_add_neg, z]
    have hfix : is_high_link_section A k (smoothLinkSobolev A hs 0 high) := by
      simp only [is_high_link_section, lowerLinkJet_smoothLinkSobolev, hhigh]
      exact (simonModel_high_iff_orthogonal A _).mpr (S.sub_starProjection_mem_orthogonal z)
    have h := hpair high hfix
    rw [hhigh, inner_sub_right, (S.mem_orthogonal' x).mp hx.2 low hlow, sub_zero] at h
    exact h
  have hclosed : IsClosed
      {w : LinkSobolev A 0 | ⟪x, (w.val : LinkJetL2 A 0)⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const
  have h := (denseRange_smoothLinkSobolev A hs 0).induction_on
    (p := fun w : LinkSobolev A 0 => ⟪x, w.val⟫_ℝ = 0) ⟨x,hx.1⟩ hclosed hall
  exact inner_self_eq_zero.mp h

omit [CompactSpace Γ] in
/-- Two geometric high vectors with identical pairings on all smooth high
sections are equal. -/
theorem eq_of_simonHighPairings {x y : LinkJetL2 A 0}
    (hx : x ∈ linkSobolevSubspace A 0 ⊓ (simonModelLowSpace A k)ᗮ)
    (hy : y ∈ linkSobolevSubspace A 0 ⊓ (simonModelLowSpace A k)ᗮ)
    (hpair : ∀ u : SmoothNormalSection A,
      is_high_link_section A k (smoothLinkSobolev A hs 0 u) →
      ⟪x, (smoothLinkSobolev A hs 0 u).val⟫_ℝ =
        ⟪y, (smoothLinkSobolev A hs 0 u).val⟫_ℝ) : x = y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_simonHighPairings (hs := hs) (Submodule.sub_mem _ hx hy)
  intro u hu
  rw [inner_sub_left, hpair u hu, sub_self]

end
end Schauder.Analyticity
