import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyDegreeOne
import Schauder.Geometry.Link.Jacobi.LinkJacobiEigenOrthogonality
import Schauder.Geometry.Link.Jacobi.LinkTranslationJacobi

/-! # The translation and degree-one moments of an annular normal displacement -/

namespace Schauder.Analyticity

open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The translation moment takes values in the range of the normal components
of constant ambient translations. -/
noncomputable abbrev unitAnnulusTranslationMomentSubspace (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) : Submodule ℝ (LinkJetL2 A 0) :=
  LinearMap.range (linkTranslationJetLinear A hsphere)

/-- The two annular gauge moments are orthogonal projections of the angular
normal displacement onto the translation and degree-one subspaces. -/
noncomputable def unitAnnulusGaugeMoments (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    LinkJetL2 A 0 →L[ℝ]
      (unitAnnulusTranslationMomentSubspace A hsphere × linkDegreeOneSubspace A k) := by
  letI : CompleteSpace (unitAnnulusTranslationMomentSubspace A hsphere) :=
    FiniteDimensional.completeSpace ℝ _
  exact (unitAnnulusTranslationMomentSubspace A hsphere).orthogonalProjectionOnto.prod
    (linkDegreeOneSubspace A k).orthogonalProjectionOnto

/-- Translation jets and degree-one jets are orthogonal at a minimal spherical
link when the degree-one eigenvalue is positive. -/
theorem unitAnnulusTranslationMomentSubspace_le_orthogonal_degreeOne
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} (hk : 2 ≤ k) :
    unitAnnulusTranslationMomentSubspace A hsphere ≤ (linkDegreeOneSubspace A k)ᗮ := by
  intro v hv
  apply ((linkDegreeOneSubspace A k).mem_orthogonal' v).2
  intro w hw
  have hvzero : v ∈ linkEigenJets A 0 :=
    linkTranslationJets_subset_zeroEigenJets A hmin hsphere
      ((linkTranslationJets_eq_range A hsphere).symm ▸ hv)
  have hwone : w ∈ linkEigenJets A ((k : ℝ) - 1) :=
    coe_linkDegreeOneSubspace_eq_linkEigenJets A hsphere k ▸ hw
  have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact inner_eq_zero_of_mem_linkEigenJets A hsphere (by linarith only [hkreal]) hvzero hwone

/-- Applying the two gauge moments to the model normal variation yields the
translation and degree-one blocks with vanishing cross terms. -/
theorem unitAnnulusGaugeMoments_modelVariation (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {k : ℕ} (hk : 2 ≤ k) (r : ℝ) (a : Vec d) (b : linkDegreeOneSubspace A k) :
    unitAnnulusGaugeMoments A hsphere k (-(linkTranslationJetLinear A hsphere a) - r • b.val) =
      (-((linkTranslationJetLinear A hsphere).rangeRestrict a), -(r • b)) := by
  let R := unitAnnulusTranslationMomentSubspace A hsphere
  let : CompleteSpace R := FiniteDimensional.completeSpace ℝ _
  have hab : R ≤ (linkDegreeOneSubspace A k)ᗮ :=
    unitAnnulusTranslationMomentSubspace_le_orthogonal_degreeOne A hmin hsphere hk
  have ha : linkTranslationJetLinear A hsphere a ∈ (linkDegreeOneSubspace A k)ᗮ :=
    hab ⟨a, rfl⟩
  have hb : b.val ∈ Rᗮ :=
    Submodule.orthogonal_le hab (Submodule.le_orthogonal_orthogonal _ b.property)
  refine Prod.ext ?_ ?_
  · change R.orthogonalProjectionOnto (-(linkTranslationJetLinear A hsphere a) - r • b.val) =
      -((linkTranslationJetLinear A hsphere).rangeRestrict a)
    rw [map_sub, map_neg, map_smul, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hb,
      smul_zero, sub_zero]
    exact congrArg Neg.neg
      (R.orthogonalProjectionOnto_mem_subspace_eq_self ((linkTranslationJetLinear A hsphere).rangeRestrict a))
  · change (linkDegreeOneSubspace A k).orthogonalProjectionOnto
        (-(linkTranslationJetLinear A hsphere a) - r • b.val) = -(r • b)
    rw [map_sub, map_neg, map_smul, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal ha,
      neg_zero, zero_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

set_option maxHeartbeats 900000 in
/-- A smooth normal variation with the model's translation and degree-one
velocities has the corresponding order-zero angular jet. -/
theorem smoothLinkSobolev_zero_eq_unitAnnulusModelNormalVariation
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (r : ℝ) (a : Vec d) (b : ↥(linkDegreeOneSubspace A k))
    (v ξ : SmoothNormalSection A)
    (hv : satisfies_link_eigen_equation A ((k : ℝ) - 1) v)
    (hb : normalizedLinkParameter A k v b)
    (hξ : ∀ θ : Γ, ξ.val θ = -(linkTranslationSection A hsphere a).val θ - r • v.val θ) :
    (smoothLinkSobolev A hsphere 0 ξ).val =
      -linkTranslationJetLinear A hsphere a - r • b.val := by
  let vJet := (smoothLinkSobolev A hsphere 0 v).val
  have hvJet : vJet ∈ linkDegreeOneSubspace A k := by
    change vJet ∈ (linkDegreeOneSubspace A k : Set (LinkJetL2 A 0))
    rw [coe_linkDegreeOneSubspace_eq_linkEigenJets A hsphere k]
    exact ⟨v, hv, ae_smoothLinkSobolev A hsphere v⟩
  have hb' : (linkDegreeOneSubspace A k).orthogonalProjectionOnto vJet = b :=
    (normalizedLinkParameter_iff_projection hsphere v b).mp hb
  have hproj : (linkDegreeOneSubspace A k).orthogonalProjectionOnto vJet =
      (⟨vJet, hvJet⟩ : ↥(linkDegreeOneSubspace A k)) :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨vJet, hvJet⟩ : ↥(linkDegreeOneSubspace A k))
  have hvb : vJet = b.val := congrArg Subtype.val (hproj.symm.trans hb')
  have hcomb (θ : Γ) : ξ.val θ = (-1 : ℝ) • (linkTranslationSection A hsphere a).val θ +
      (-r) • v.val θ := by
    simpa only [neg_smul, one_smul, sub_eq_add_neg] using hξ θ
  have h := smoothLinkSobolev_linear_combination A hsphere 0
    (linkTranslationSection A hsphere a) v ξ (-1) (-r) hcomb
  have hJet : (smoothLinkSobolev A hsphere 0 ξ).val =
      (-1 : ℝ) • linkTranslationJetLinear A hsphere a + (-r) • vJet :=
    congrArg Subtype.val h
  rw [hJet, hvb, neg_one_smul, neg_smul, sub_eq_add_neg]

/-- The order-zero moments of a smooth model variation have exactly the two
diagonal blocks in the annular gauge linearization. -/
theorem unitAnnulusGaugeMoments_of_smoothNormalVariation
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} (hk : 2 ≤ k)
    (r : ℝ) (a : Vec d) (b : ↥(linkDegreeOneSubspace A k))
    (v ξ : SmoothNormalSection A)
    (hv : satisfies_link_eigen_equation A ((k : ℝ) - 1) v)
    (hb : normalizedLinkParameter A k v b)
    (hξ : ∀ θ : Γ, ξ.val θ = -(linkTranslationSection A hsphere a).val θ - r • v.val θ) :
    unitAnnulusGaugeMoments A hsphere k (smoothLinkSobolev A hsphere 0 ξ).val =
      (-((linkTranslationJetLinear A hsphere).rangeRestrict a), -(r • b)) := by
  rw [smoothLinkSobolev_zero_eq_unitAnnulusModelNormalVariation A hsphere k r a b v ξ hv hb hξ]
  exact unitAnnulusGaugeMoments_modelVariation A hmin hsphere hk r a b

end Schauder.Analyticity
