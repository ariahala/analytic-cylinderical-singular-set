import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeMoments
import Schauder.Geometry.Link.Spectral.LinkExceptionalEigenjets
import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiSection
import Schauder.Geometry.Link.Jacobi.LinkJacobiLinear
import Schauder.Geometry.Link.Spectral.LinkOrderOneJacobiEnergy

/-! # The normal index form of the model cone in its three angular modes -/

namespace Schauder.Analyticity

open Set MeasureTheory
open scoped InnerProductSpace
open private mem_closedSpan_orthogonal from Schauder.Geometry.Link.Spectral.LinkExceptionalEigenjets
noncomputable section

variable {l d k : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)

/-- The normal component of a slice velocity in the angular Hilbert space. -/
def simonModelNormalVelocity (a : Vec d) (b : linkDegreeOneSubspace A k) (h : LinkJetL2 A 0) (r : ℝ) :
    LinkJetL2 A 0 := linkTranslationJetLinear A hs a + r • b.val + h

/-- The closed low-mode subspace removed by the high-mode constraint. -/
abbrev simonModelLowSpace (A : LinkAtlas l Γ) (k : ℕ) :=
  (Submodule.span ℝ (linkTranslationJets A ∪ linkEigenJets A ((k : ℝ)-1))).topologicalClosure

private instance : CompleteSpace ↥(simonModelLowSpace A k) :=
  (show IsClosed (simonModelLowSpace A k : Set (LinkJetL2 A 0)) from isClosed_closure).completeSpace_coe

theorem simonModel_high_iff_orthogonal (h : LinkJetL2 A 0) :
    linkHighProjection A k h = h ↔ h ∈ (simonModelLowSpace A k)ᗮ := by
  let S := simonModelLowSpace A k
  change h - (S.orthogonalProjectionOnto h).val = h ↔ _
  exact ⟨fun h => Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (Subtype.ext (sub_eq_self.mp h)),
    fun h => by rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr h]; exact sub_zero _⟩

private theorem high_inner_low {h : LinkJetL2 A 0} (hh : linkHighProjection A k h = h)
    (a : Vec d) (b : linkDegreeOneSubspace A k) :
    ⟪h,linkTranslationJetLinear A hs a⟫_ℝ = 0 ∧ ⟪h,b.val⟫_ℝ = 0 := by
  have horth := ((simonModelLowSpace A k).mem_orthogonal' h).mp ((simonModel_high_iff_orthogonal A h).mp hh)
  have ha : linkTranslationJetLinear A hs a ∈ linkTranslationJets A := by
    rw [linkTranslationJets_eq_range A hs]; exact ⟨a,rfl⟩
  have hb := (coe_linkDegreeOneSubspace_eq_linkEigenJets A hs k).subset b.property
  exact ⟨horth _ (Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ha))),
    horth _ (Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr hb)))⟩

/-- The polarized angular mass form splits in the actual angular L² metric,
including the Gram metric on the translations. -/
theorem inner_simonModelNormalVelocity (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k)
    (a a' : Vec d) (b b' : linkDegreeOneSubspace A k) {u u' : LinkJetL2 A 0}
    (hu : linkHighProjection A k u = u) (hu' : linkHighProjection A k u' = u')
    (r s : ℝ) :
    ⟪simonModelNormalVelocity A hs a b u r,simonModelNormalVelocity A hs a' b' u' s⟫_ℝ =
      ⟪linkTranslationJetLinear A hs a,linkTranslationJetLinear A hs a'⟫_ℝ +
        r*s*⟪b,b'⟫_ℝ + ⟪u,u'⟫_ℝ := by
  have htb (w : Vec d) (z : linkDegreeOneSubspace A k) :
      ⟪linkTranslationJetLinear A hs w,z.val⟫_ℝ = 0 :=
    ((linkDegreeOneSubspace A k).mem_orthogonal' _).mp
      (unitAnnulusTranslationMomentSubspace_le_orthogonal_degreeOne A hmin hs hk ⟨w,rfl⟩) _ z.property
  obtain ⟨hu₀,hu₁⟩ := high_inner_low A hs hu a' b'
  obtain ⟨hv₀,hv₁⟩ := high_inner_low A hs hu' a b
  have ht' := (real_inner_comm _ _).trans (htb a' b)
  have hv₀' := (real_inner_comm _ _).trans hv₀
  have hv₁' := (real_inner_comm _ _).trans hv₁
  simp only [simonModelNormalVelocity,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,htb,ht',hu₀,hu₁,hv₀',hv₁',mul_zero,zero_add,add_zero]
  change _ = _ + r*s*⟪b.val,b'.val⟫_ℝ + _
  ring

/-- The negative of the actual link Jacobi operator, as a smooth section. -/
def simonNegativeLinkJacobi (u : SmoothNormalSection A) : SmoothNormalSection A :=
  (A.exists_shiftedJacobi_smoothSection hs 0 u).choose

theorem simonNegativeLinkJacobi_chart (u : SmoothNormalSection A) (i : Fin A.count)
    (p : (A.param i).source) :
    ((simonNegativeLinkJacobi A hs u).val ((A.param i) p.val)).val = -linkJacobiAt A u i p := by
  simpa only [simonNegativeLinkJacobi,zero_smul,zero_sub] using (A.exists_shiftedJacobi_smoothSection hs 0 u).choose_spec i p

/-- Pairing the true angular operator with an eigensection moves the operator
to that section by the link Green identity. -/
theorem inner_simonNegativeLinkJacobi_eigen (u : SmoothNormalSection A) {μ : ℝ}
    {w : LinkJetL2 A 0} (hw : w ∈ linkEigenJets A μ) :
    ⟪(smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs u)).val,w⟫_ℝ =
      μ * ⟪(smoothLinkSobolev A hs 0 u).val,w⟫_ℝ := by
  obtain ⟨v,hv,hrep⟩ := hw
  let J := simonNegativeLinkJacobi A hs
  have he (θ : Γ) : ((J v).val θ).val = μ • (v.val θ).val := by
    obtain ⟨i,hi⟩ := A.covers θ
    let p : (A.param i).source := ⟨(A.param i).symm θ,(A.param i).map_target hi⟩
    have hθ : A.param i p = θ := (A.param i).right_inv hi
    rw [← hθ]
    exact (simonNegativeLinkJacobi_chart A hs v i p).trans (hv i p)
  have hg := A.integral_inner_shiftedJacobi_eq hs 0 u v (J u) (J v)
    (A.exists_shiftedJacobi_smoothSection hs 0 u).choose_spec
    (A.exists_shiftedJacobi_smoothSection hs 0 v).choose_spec
  rw [inner_smoothLinkJet_zero A (J u) v _ _ (ae_smoothLinkSobolev A hs (J u)) hrep,
      inner_smoothLinkJet_zero A u v _ _ (ae_smoothLinkSobolev A hs u) hrep,hg]
  simp only [he,real_inner_smul_right,integral_const_mul]

/-- The full negative Jacobi image of a smooth high section is again high. -/
theorem simonNegativeLinkJacobi_high (hmin : is_minimal_spherical_link A)
    (u : SmoothNormalSection A) (hu : linkHighProjection A k (smoothLinkSobolev A hs 0 u).val =
      (smoothLinkSobolev A hs 0 u).val) :
    let J := (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs u)).val
    linkHighProjection A k J = J := by
  intro J
  apply (simonModel_high_iff_orthogonal A J).mpr
  apply mem_closedSpan_orthogonal
  rintro w (hw|hw)
  · simpa only [zero_mul] using inner_simonNegativeLinkJacobi_eigen A hs u
      (linkTranslationJets_subset_zeroEigenJets A hmin hs hw)
  · have hb : w ∈ linkDegreeOneSubspace A k := (coe_linkDegreeOneSubspace_eq_linkEigenJets A hs k).symm.subset hw
    rw [show ⟪J,w⟫_ℝ = _ from inner_simonNegativeLinkJacobi_eigen A hs u hw,
      (high_inner_low A hs hu 0 ⟨w,hb⟩).2,mul_zero]

end
end Schauder.Analyticity
