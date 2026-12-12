import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAngularIndex
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHighAngularGreen

/-! # The high model Jacobi source and its scaled Euler balance -/

namespace Schauder.Analyticity
open MeasureTheory
open scoped InnerProductSpace
open private addScaledSection jet_addScaledSection negativeJacobi_addScaledSection from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAngularIndex
noncomputable section
variable {l d k n : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)

/-- Angular coefficient obtained by taking two derivatives of the relative Gram density. -/
def simonModelAngularAreaHessian (u : SmoothNormalSection A) : ℝ :=
  ∑ i : Fin A.count, ∫ x in A.integrationCell i,
    let U := fun y => (u.val (A.param i y)).val
    let G := linkChartMetric (A.param i) x
    let area (t : ℝ) := Real.sqrt (Matrix.gram ℝ (fun a =>
      linkChartVector (A.param i) a x + t • chartPartial a U x)).det / Real.sqrt G.det
    Real.sqrt G.det * deriv (deriv area) 0 ∂(volume : Measure (Vec l))

/-- Polarized high angular source in the independent value and angular slots. -/
def simonModelAngularAreaPairing (u w : SmoothNormalSection A) : ℝ :=
  (simonModelAngularAreaHessian A (addScaledSection A u w 1) -
    simonModelAngularAreaHessian A (addScaledSection A u w (-1))) / 4

private theorem angularAreaHessian_eq_inner (hmin : is_minimal_spherical_link A) (u : SmoothNormalSection A) :
    simonModelAngularAreaHessian A u =
      ⟪(smoothLinkSobolev A hs 0 u).val,(smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs u)).val⟫_ℝ :=
  (integral_modelAngularNormalArea_hessian A hmin u).trans (inner_smoothLinkSobolev_zero A hs u _).symm

/-- The mixed angular Hessian from the Gram chart represents the negative
Jacobi operator tested against any smooth normal field. -/
theorem simonModelAngularAreaPairing_eq_negativeJacobi (hmin : is_minimal_spherical_link A)
    (u w : SmoothNormalSection A) :
    simonModelAngularAreaPairing A u w =
      ⟪(smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs u)).val,(smoothLinkSobolev A hs 0 w).val⟫_ℝ := by
  let U := (smoothLinkSobolev A hs 0 u).val
  let W := (smoothLinkSobolev A hs 0 w).val
  let J := fun z => (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs z)).val
  have hself : ⟪U,J w⟫_ℝ = ⟪J u,W⟫_ℝ := by
    simp only [U,W,J,inner_smoothLinkSobolev_zero]
    exact (A.integral_inner_shiftedJacobi_eq hs 0 u w _ _
      (A.exists_shiftedJacobi_smoothSection hs 0 u).choose_spec
      (A.exists_shiftedJacobi_smoothSection hs 0 w).choose_spec).symm
  simp only [simonModelAngularAreaPairing,angularAreaHessian_eq_inner A hs hmin,
    negativeJacobi_addScaledSection,jet_addScaledSection]
  change (⟪U + (1:ℝ) • W,J u + (1:ℝ) • J w⟫_ℝ -
    ⟪U + (-1:ℝ) • W,J u + (-1:ℝ) • J w⟫_ℝ) / 4 = ⟪J u,W⟫_ℝ
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hself,real_inner_comm W (J u)]
  ring

/-- Testing the base flux and the angular source from the model area against
a fixed high section gives the manuscript's scaled high operator at positive radius. -/
theorem scaled_simonModelHighJacobiBalance (hmin : is_minimal_spherical_link A)
    (h : Point n → SmoothNormalSection A) (w : SmoothNormalSection A) {p : Point n} (hp : 0 < p.1)
    (hd : ∀ j, DifferentiableAt ℝ (dirDeriv (coordDir n j) (fun x => (smoothLinkSobolev A hs 0 (h x)).val)) p) :
    let H := fun x => (smoothLinkSobolev A hs 0 (h x)).val
    let W := (smoothLinkSobolev A hs 0 w).val
    let J := (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (h p))).val
    let F := fun j x => ⟪dirDeriv (coordDir n j) H x,W⟫_ℝ
    ((k:ℝ)-1)*F 0 p + p.1 * (∑ j, dirDeriv (coordDir n j) (F j) p) -
        p.1⁻¹ * simonModelAngularAreaPairing A (h p) w =
      ⟪p.1 • (translationOp k H p - (p.1^2)⁻¹ • J),W⟫_ℝ := by
  intro H W J F
  rw [simonModelAngularAreaPairing_eq_negativeJacobi A hs hmin]
  let e := innerSL ℝ W
  have hv (z : LinkJetL2 A 0) : e z = ⟪z,W⟫_ℝ := by
    change ⟪W,z⟫_ℝ = ⟪z,W⟫_ℝ
    exact real_inner_comm z W
  have hf (j : Fin (n+1)) : dirDeriv (coordDir n j) (F j) p =
      ⟪dirDeriv (coordDir n j) (dirDeriv (coordDir n j) H) p,W⟫_ℝ := by
    have hF : F j = fun x => e (dirDeriv (coordDir n j) H x) := funext fun _ => (hv _).symm
    rw [hF,← hv]
    exact congrArg (fun L : Point n →L[ℝ] ℝ => L (coordDir n j))
      ((e.hasFDerivAt.comp p (hd j).hasFDerivAt).fderiv)
  have hsum : (∑ j, dirDeriv (coordDir n j) (F j) p) =
      ∑ j, ⟪dirDeriv (coordDir n j) (dirDeriv (coordDir n j) H) p,W⟫_ℝ := Finset.sum_congr rfl fun j _ => hf j
  rw [hsum]
  simp only [Fin.sum_univ_succ,F,coordDir,Fin.cases_zero,Fin.cases_succ,translationOp,
    real_inner_smul_left,inner_sub_left,inner_add_left,sum_inner]
  change _ - p.1⁻¹ * ⟪J,W⟫_ℝ = _
  field_simp [hp.ne']
  ring

end
end Schauder.Analyticity
