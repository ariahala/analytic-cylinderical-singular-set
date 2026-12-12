import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.PhysicalAngularSobolevJet
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeContinuousJet
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeMoments
import Schauder.Geometry.Link.Spectral.LinkExceptionalEigenjets

/-! # Vanishing gauge moments and the high angular subspace -/

namespace Schauder.Analyticity

open Set
open scoped InnerProductSpace
open private mem_closedSpan_orthogonal from Schauder.Geometry.Link.Spectral.LinkExceptionalEigenjets

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The two moment conditions of the physical slice remove exactly the translation
and degree-one modes used in the high projection of the mixed estimates. -/
theorem linkHighProjection_eq_self_of_gaugeMoments_zero
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (u : LinkJetL2 A 0)
    (h : unitAnnulusGaugeMoments A hsphere k u = 0) : linkHighProjection A k u = u := by
  let T := unitAnnulusTranslationMomentSubspace A hsphere
  let B := linkDegreeOneSubspace A k
  let S := (Submodule.span ℝ (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ)-1))).topologicalClosure
  let _ : CompleteSpace T := FiniteDimensional.completeSpace ℝ _
  let _ : CompleteSpace S := (show IsClosed (S : Set (LinkJetL2 A 0)) from isClosed_closure).completeSpace_coe
  have ht : T.orthogonalProjectionOnto u = 0 := congrArg Prod.fst h
  have hb : B.orthogonalProjectionOnto u = 0 := congrArg Prod.snd h
  have hT := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp ht
  have hB := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hb
  have hS : u ∈ Sᗮ := by
    apply mem_closedSpan_orthogonal
    rintro w (hw|hw)
    · apply (T.mem_orthogonal' u).mp hT w
      rwa [linkTranslationJets_eq_range A hsphere] at hw
    · apply (B.mem_orthogonal' u).mp hB w
      rwa [← coe_linkDegreeOneSubspace_eq_linkEigenJets A hsphere k] at hw
  change u - (S.orthogonalProjectionOnto u).val = u
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hS]
  exact sub_zero u

/-- The actual smooth Sobolev realization is high at every order when its
continuous angular section satisfies the nonlinear gauge moments. -/
theorem is_high_smoothLinkSobolev_of_gaugeMoments_zero [CompactSpace Γ]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k s : ℕ)
    (u : SmoothNormalSection A) (f : C(Γ,Vec d)) (hf : ∀ θ, f θ = (u.val θ).val)
    (h : unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A f) = 0) :
    is_high_link_section A k (smoothLinkSobolev A hsphere s u) := by
  dsimp only [is_high_link_section]
  rw [lowerLinkJet_smoothLinkSobolev,← linkContinuousJetL_eq_smoothLinkSobolev A hsphere u f hf]
  exact linkHighProjection_eq_self_of_gaugeMoments_zero A hsphere k _ h

/-- Evaluating the zero-order Sobolev tensor realizes the high component of the
original continuous divided height at the physical point. -/
theorem RealizesPhysicalAngularJet.is_high [CompactSpace Γ] {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
    {s k : ℕ} {Q : Point n → C(Γ, Vec d)} {p : Point n}
    {T : Point n [×0]→L[ℝ] LinkSobolev A s} (hT : RealizesPhysicalAngularJet A hsphere s 0 Q p T)
    (hm : unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (Q p)) = 0) :
    is_high_link_section A k (T 0) := by
  obtain ⟨u,hu,h⟩ := hT 0
  rw [h]
  apply is_high_smoothLinkSobolev_of_gaugeMoments_zero A hsphere k s u (Q p) _ hm
  intro θ
  simpa using (hu θ).symm

end Schauder.Analyticity
