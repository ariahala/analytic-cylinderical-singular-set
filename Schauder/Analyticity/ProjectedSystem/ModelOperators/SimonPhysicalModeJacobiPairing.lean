import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelJacobiEnergy
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelHighJacobiBalance

/-! # The three polarized coefficients of the model area -/

namespace Schauder.Analyticity
open MeasureTheory
open scoped InnerProductSpace
noncomputable section

open private addScaledSection jet_addScaledSection negativeJacobi_addScaledSection
  from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAngularIndex

variable {n d k l : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖=1)

/-- Linear combination in the original smooth normal-section space. -/
def simonTestHeightCombination (u w : SmoothNormalSection A) (c : ℝ) :=
  addScaledSection A u w c

theorem simonTestHeightCombination_high (u w : SmoothNormalSection A) (c : ℝ)
    (hu : is_high_link_section A k (smoothLinkSobolev A hs 0 u))
    (hw : is_high_link_section A k (smoothLinkSobolev A hs 0 w)) :
    is_high_link_section A k (smoothLinkSobolev A hs 0 (simonTestHeightCombination A u w c)) := by
  simp only [is_high_link_section,lowerLinkJet_smoothLinkSobolev,simonModel_high_iff_orthogonal,
    simonTestHeightCombination,jet_addScaledSection] at *
  exact Submodule.add_mem _ hu (Submodule.smul_mem _ c hw)

/-- Mixed base gradient form for Hilbert-valued test data. -/
def simonTestGradientPairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w : Point n → E) (p : Point n) : ℝ :=
  ∑ j, ⟪dirDeriv (coordDir n j) u p, dirDeriv (coordDir n j) w p⟫_ℝ

private theorem four_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w : E) : ‖u+w‖^2-‖u-w‖^2 = 4*⟪u,w⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_comm w u]
  ring

private theorem gradient_polarization {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w : Point n → E) (p : Point n) (hu : DifferentiableAt ℝ u p) (hw : DifferentiableAt ℝ w p) :
    (∑ j, ‖dirDeriv (coordDir n j) (u+w) p‖^2) - (∑ j, ‖dirDeriv (coordDir n j) (u-w) p‖^2) =
      4 * simonTestGradientPairing u w p := by
  rw [← Finset.sum_sub_distrib,simonTestGradientPairing,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [dirDeriv,(hu.hasFDerivAt.add hw.hasFDerivAt).fderiv,
    (hu.hasFDerivAt.sub hw.hasFDerivAt).fderiv,add_apply,sub_apply]
  exact four_inner _ _

/-- Polarizing the degree-one area term gives its radial weight times the
ordinary gradient pairing of the two label fields. -/
theorem polarize_simonDegreeOneEnergy (b β : Point n → linkDegreeOneSubspace A k) (p : Point n)
    (hb : DifferentiableAt ℝ b p) (hβ : DifferentiableAt ℝ β p) :
    p.1^(k+1) * (∑ j, ‖dirDeriv (coordDir n j) (b+β) p‖^2) -
      p.1^(k+1) * (∑ j, ‖dirDeriv (coordDir n j) (b-β) p‖^2) =
      4 * (p.1^(k+1) * simonTestGradientPairing b β p) := by
  rw [← mul_sub,gradient_polarization b β p hb hβ]; ring

/-- The translation component of the physical weak Jacobi form. -/
def simonTranslationJacobiPairing (k : ℕ) (a α : Point n → Vec d) (p : Point n) : ℝ :=
  p.1^(k-1) * ∑ j, ⟪simonTranslationGramOperator A hs (dirDeriv (coordDir n j) a p),
    dirDeriv (coordDir n j) α p⟫_ℝ

theorem polarize_simonTranslationEnergy (k : ℕ) (a α : Point n → Vec d) (p : Point n)
    (ha : DifferentiableAt ℝ a p) (hα : DifferentiableAt ℝ α p) :
    simonModelTranslationEnergyDensity A hs k (a+α) p - simonModelTranslationEnergyDensity A hs k (a-α) p =
      4 * simonTranslationJacobiPairing A hs k a α p := by
  let T := (linkTranslationJetLinear A hs).toContinuousLinearMap
  have ht (u w : Vec d) : ⟪simonTranslationGramOperator A hs u,w⟫_ℝ = ⟪T u,T w⟫_ℝ :=
    T.adjoint_inner_left w (T u)
  simp only [simonModelTranslationEnergyDensity,simonTranslationJacobiPairing,ht]
  rw [← mul_sub,← Finset.sum_sub_distrib,mul_left_comm]
  apply congrArg (p.1^(k-1) * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [dirDeriv,(ha.hasFDerivAt.add hα.hasFDerivAt).fderiv,
    (ha.hasFDerivAt.sub hα.hasFDerivAt).fderiv,add_apply,sub_apply,map_add,map_sub,real_inner_self_eq_norm_sq]
  exact four_inner _ _

/-- The high weak current contains the base gradients and the negative link
Jacobi operator, evaluated in the angular Hilbert space. -/
def simonHighJacobiPairing (k : ℕ) (h w : Point n → SmoothNormalSection A) (p : Point n) : ℝ :=
  p.1^(k-1) * (simonTestGradientPairing (fun q => (smoothLinkSobolev A hs 0 (h q)).val)
    (fun q => (smoothLinkSobolev A hs 0 (w q)).val) p +
    (p.1^2)⁻¹ * ⟪(smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (h p))).val,
      (smoothLinkSobolev A hs 0 (w p)).val⟫_ℝ)

theorem polarize_simonHighEnergy (k : ℕ)
    (h w : Point n → SmoothNormalSection A) (p : Point n)
    (hh : DifferentiableAt ℝ (fun q => (smoothLinkSobolev A hs 0 (h q)).val) p)
    (hw : DifferentiableAt ℝ (fun q => (smoothLinkSobolev A hs 0 (w q)).val) p) :
    simonModelHighEnergyDensity A hs k (fun q => simonTestHeightCombination A (h q) (w q) 1) p -
    simonModelHighEnergyDensity A hs k (fun q => simonTestHeightCombination A (h q) (w q) (-1)) p =
      4 * simonHighJacobiPairing A hs k h w p := by
  let H := fun q => (smoothLinkSobolev A hs 0 (h q)).val
  let W := fun q => (smoothLinkSobolev A hs 0 (w q)).val
  let J := fun u => (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs u)).val
  have hself : ⟪H p,J (w p)⟫_ℝ = ⟪J (h p),W p⟫_ℝ := by
    simp only [H,W,J,inner_smoothLinkSobolev_zero]
    exact (A.integral_inner_shiftedJacobi_eq hs 0 (h p) (w p) _ _
      (A.exists_shiftedJacobi_smoothSection hs 0 (h p)).choose_spec
      (A.exists_shiftedJacobi_smoothSection hs 0 (w p)).choose_spec).symm
  have hj (c : ℝ) : (fun q => (smoothLinkSobolev A hs 0 (simonTestHeightCombination A (h q) (w q) c)).val) =
      H + c • W := funext fun q => jet_addScaledSection A hs (h q) (w q) c
  unfold simonModelHighEnergyDensity simonHighJacobiPairing
  rw [hj,hj,one_smul,neg_one_smul,← sub_eq_add_neg]
  simp_rw [← inner_smoothLinkSobolev_zero A hs]
  simp only [simonTestHeightCombination,negativeJacobi_addScaledSection,jet_addScaledSection,one_smul,
    neg_one_smul,← sub_eq_add_neg]
  have hcross : ⟪J (w p),H p⟫_ℝ = ⟪J (h p),W p⟫_ℝ := (real_inner_comm _ _).trans hself
  change _ * (_ + _ * ⟪J (h p) + J (w p),H p+W p⟫_ℝ) -
    _ * (_ + _ * ⟪J (h p) - J (w p),H p-W p⟫_ℝ) = 4 * (_ * (simonTestGradientPairing H W p + _))
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,hcross]
  have he := gradient_polarization H W p hh hw
  linear_combination p.1^(k-1) * he

end
end Schauder.Analyticity
