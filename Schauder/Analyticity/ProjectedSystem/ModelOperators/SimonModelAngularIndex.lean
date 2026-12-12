import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelOrthogonalIndex

/-! # The angular Jacobi contribution of the full model normal velocity -/

namespace Schauder.Analyticity

open MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {l d k : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)

private def addScaledSection (u w : SmoothNormalSection A) (r : ℝ) : SmoothNormalSection A :=
  ⟨fun θ => u.val θ + r • w.val θ, fun i m => (u.property i m).add ((w.property i m).const_smul r)⟩

private theorem jet_addScaledSection (u w : SmoothNormalSection A) (r : ℝ) :
    (smoothLinkSobolev A hs 0 (addScaledSection A u w r)).val =
      (smoothLinkSobolev A hs 0 u).val + r • (smoothLinkSobolev A hs 0 w).val := by
  have he := smoothLinkSobolev_linear_combination A hs 0 u w (addScaledSection A u w r) 1 r
    (fun θ => by simp only [one_smul]; rfl)
  exact congrArg Subtype.val (by simpa only [one_smul] using he)

private theorem negativeJacobi_addScaledSection (u w : SmoothNormalSection A) (r : ℝ) :
    simonNegativeLinkJacobi A hs (addScaledSection A u w r) =
      addScaledSection A (simonNegativeLinkJacobi A hs u) (simonNegativeLinkJacobi A hs w) r := by
  apply Subtype.ext
  funext θ
  apply Subtype.ext
  obtain ⟨i,hi⟩ := A.covers θ
  let p : (A.param i).source := ⟨(A.param i).symm θ,(A.param i).map_target hi⟩
  have hθ : A.param i p = θ := (A.param i).right_inv hi
  rw [← hθ]
  change _ = ((simonNegativeLinkJacobi A hs u).val _).val + r • ((simonNegativeLinkJacobi A hs w).val _).val
  simp only [simonNegativeLinkJacobi_chart]
  rw [A.linkJacobiAt_linear_combination hs u w _ 1 r (fun θ => by simp only [one_smul]; rfl)]
  simp only [one_smul,neg_add,smul_neg]

private theorem negativeJacobi_eigen_jet (w : SmoothNormalSection A) {μ : ℝ}
    (hw : satisfies_link_eigen_equation A μ w) :
    (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs w)).val = μ • (smoothLinkSobolev A hs 0 w).val := by
  have he := smoothLinkSobolev_linear_combination A hs 0 w w (simonNegativeLinkJacobi A hs w) μ 0 (by
    intro θ
    obtain ⟨i,hi⟩ := A.covers θ
    let p : (A.param i).source := ⟨(A.param i).symm θ,(A.param i).map_target hi⟩
    have hθ : A.param i p = θ := (A.param i).right_inv hi
    rw [← hθ,zero_smul,add_zero]
    exact Subtype.ext ((simonNegativeLinkJacobi_chart A hs w i p).trans (hw i p)))
  exact congrArg Subtype.val (by simpa only [zero_smul,add_zero] using he)

/-- A smooth representative of the actual degree-one Hilbert coefficient. -/
def simonModelDegreeOneSection (b : linkDegreeOneSubspace A k) : SmoothNormalSection A :=
  ((coe_linkDegreeOneSubspace_eq_linkEigenJets A hs k).subset b.property).choose

theorem simonModelDegreeOneSection_eigen (b : linkDegreeOneSubspace A k) :
    satisfies_link_eigen_equation A ((k:ℝ)-1) (simonModelDegreeOneSection A hs b) :=
  ((coe_linkDegreeOneSubspace_eq_linkEigenJets A hs k).subset b.property).choose_spec.1

theorem simonModelDegreeOneSection_jet (b : linkDegreeOneSubspace A k) :
    (smoothLinkSobolev A hs 0 (simonModelDegreeOneSection A hs b)).val = b.val :=
  smoothLinkSobolev_eq_of_ae A hs _ ((coe_linkDegreeOneSubspace_eq_linkEigenJets A hs k).subset b.property).choose_spec.2

/-- The physical normal variation I₀a + r I₁b + h as a smooth section. -/
def simonModelNormalSection (a : Vec d) (b : linkDegreeOneSubspace A k) (u : SmoothNormalSection A)
    (r : ℝ) : SmoothNormalSection A :=
  addScaledSection A (addScaledSection A (linkTranslationSection A hs a) (simonModelDegreeOneSection A hs b) r) u 1

theorem simonModelNormalSection_jet (a : Vec d) (b : linkDegreeOneSubspace A k) (u : SmoothNormalSection A) (r : ℝ) :
    (smoothLinkSobolev A hs 0 (simonModelNormalSection A hs a b u r)).val =
      simonModelNormalVelocity A hs a b (smoothLinkSobolev A hs 0 u).val r := by
  simp only [simonModelNormalSection,jet_addScaledSection,simonModelDegreeOneSection_jet,one_smul]
  rfl

/-- Applying the true link Jacobi operator to the full normal velocity kills
translations and multiplies the degree-one component of the negative operator by k−1. -/
theorem simonModelNormalSection_negativeJacobi (hmin : is_minimal_spherical_link A)
    (a : Vec d) (b : linkDegreeOneSubspace A k) (u : SmoothNormalSection A) (r : ℝ) :
    (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (simonModelNormalSection A hs a b u r))).val =
      simonModelNormalVelocity A hs 0 b (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs u)).val (r*((k:ℝ)-1)) := by
  simp only [simonModelNormalSection,negativeJacobi_addScaledSection,jet_addScaledSection,
    negativeJacobi_eigen_jet A hs _ (satisfies_link_eigen_equation_translation A hmin hs a),
    negativeJacobi_eigen_jet A hs _ (simonModelDegreeOneSection_eigen A hs b),
    simonModelDegreeOneSection_jet,simonModelNormalVelocity,map_zero,zero_smul,zero_add,one_smul,mul_smul]

/-- The actual angular Jacobi pairing in the cone index form has no cross
terms after integration over the link. Both test variations can be chosen independently. -/
theorem simonModelNormalSection_angular_pairing (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k)
    (a c : Vec d) (b e : linkDegreeOneSubspace A k) (u w : SmoothNormalSection A)
    (hu : is_high_link_section A k (smoothLinkSobolev A hs 0 u))
    (hw : is_high_link_section A k (smoothLinkSobolev A hs 0 w)) (r s : ℝ) :
    let U := simonModelNormalSection A hs a b u r
    let W := simonModelNormalSection A hs c e w s
    (∫ θ, ⟪((simonNegativeLinkJacobi A hs U).val θ).val,(W.val θ).val⟫_ℝ ∂A.riemannianVolume) =
      ((k:ℝ)-1)*r*s*⟪b,e⟫_ℝ + ∫ θ, ⟪((simonNegativeLinkJacobi A hs u).val θ).val,(w.val θ).val⟫_ℝ ∂A.riemannianVolume := by
  intro U W
  simp only [is_high_link_section,lowerLinkJet_smoothLinkSobolev] at hu hw
  rw [← inner_smoothLinkSobolev_zero A hs,← inner_smoothLinkSobolev_zero A hs]
  dsimp only [U,W]
  rw [simonModelNormalSection_negativeJacobi A hs hmin,simonModelNormalSection_jet,
    inner_simonModelNormalVelocity A hs hmin hk _ _ _ _ (simonNegativeLinkJacobi_high A hs hmin u hu) hw]
  simp only [map_zero,inner_zero_left,zero_add]
  ring

end
end Schauder.Analyticity
