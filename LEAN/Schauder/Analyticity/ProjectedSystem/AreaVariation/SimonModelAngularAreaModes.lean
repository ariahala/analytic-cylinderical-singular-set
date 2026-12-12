import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAngularIndex
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHighAngularGreen

/-! # Angular Gram area for a divided height and a moving label -/

namespace Schauder.Analyticity
open MeasureTheory
open scoped InnerProductSpace
open private high_inner_low from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelOrthogonalIndex
open private addScaledSection jet_addScaledSection negativeJacobi_addScaledSection negativeJacobi_eigen_jet from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAngularIndex
noncomputable section
variable {l d k : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)

/-- Angular velocity in the scaled physical frame, before taking its angular derivative. -/
def simonModelDividedNormalSection (b : linkDegreeOneSubspace A k) (h : SmoothNormalSection A) (r : ℝ) :=
  addScaledSection A (simonModelDegreeOneSection A hs b) h r⁻¹

theorem simonModelDividedNormalSection_apply (b : linkDegreeOneSubspace A k) (h : SmoothNormalSection A)
    (r : ℝ) (θ : Γ) :
    ((simonModelDividedNormalSection A hs b h r).val θ).val =
      ((simonModelDegreeOneSection A hs b).val θ).val + r⁻¹ • (h.val θ).val := rfl

private theorem inner_degreeOne_add_high {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b h j : E) (s μ : ℝ) (hb : ⟪h,b⟫_ℝ = 0) (hj : ⟪j,b⟫_ℝ = 0) :
    ⟪b+s • h,μ • b+s • j⟫_ℝ = μ * ‖b‖^2 + s^2 * ⟪j,h⟫_ℝ := by
  have hbj := (real_inner_comm j b).trans hj
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [hb,hbj,real_inner_self_eq_norm_sq,real_inner_comm j h]
  ring

private theorem dividedSection_jet (b : linkDegreeOneSubspace A k) (h : SmoothNormalSection A) (r : ℝ) :
    (smoothLinkSobolev A hs 0 (simonModelDividedNormalSection A hs b h r)).val =
      b.val + r⁻¹ • (smoothLinkSobolev A hs 0 h).val := by
  rw [simonModelDividedNormalSection,jet_addScaledSection,simonModelDegreeOneSection_jet]

private theorem dividedSection_jacobi_jet (b : linkDegreeOneSubspace A k) (h : SmoothNormalSection A) (r : ℝ) :
    (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (simonModelDividedNormalSection A hs b h r))).val =
      ((k:ℝ)-1) • b.val + r⁻¹ • (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs h)).val := by
  simp only [simonModelDividedNormalSection,negativeJacobi_addScaledSection,jet_addScaledSection,
    negativeJacobi_eigen_jet A hs _ (simonModelDegreeOneSection_eigen A hs b),simonModelDegreeOneSection_jet]

set_option maxHeartbeats 800000 in
private theorem dividedSection_jacobi_inner (hmin : is_minimal_spherical_link A)
    (b : linkDegreeOneSubspace A k) (h : SmoothNormalSection A)
    (hh : is_high_link_section A k (smoothLinkSobolev A hs 0 h)) (r : ℝ) :
    let W := simonModelDividedNormalSection A hs b h r
    ⟪(smoothLinkSobolev A hs 0 W).val,(smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs W)).val⟫_ℝ =
      ((k:ℝ)-1) * ‖b‖^2 + (r^2)⁻¹ *
        ⟪(smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs h)).val,(smoothLinkSobolev A hs 0 h).val⟫_ℝ := by
  dsimp only
  simp only [is_high_link_section,lowerLinkJet_smoothLinkSobolev] at hh
  have hJ := simonNegativeLinkJacobi_high A hs hmin h hh
  rw [dividedSection_jacobi_jet,dividedSection_jet]
  exact (inner_degreeOne_add_high b.val _ _ r⁻¹ ((k:ℝ)-1)
    (high_inner_low A hs hh 0 b).2 (high_inner_low A hs hJ 0 b).2).trans (by simp only [inv_pow]; rfl)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- For the physical divided field I₁b+h/r, the angular Gram-area Hessian
is the degree-one mass plus the high Jacobi potential divided by r². -/
theorem integral_modelAngularArea_modes (hmin : is_minimal_spherical_link A)
    (b : linkDegreeOneSubspace A k) (h : SmoothNormalSection A)
    (hh : is_high_link_section A k (smoothLinkSobolev A hs 0 h)) (r : ℝ) :
    let W := simonModelDividedNormalSection A hs b h r
    (∑ i : Fin A.count, ∫ x in A.integrationCell i,
      let H := fun y => (W.val (A.param i y)).val
      let area (t : ℝ) := Real.sqrt (Matrix.gram ℝ (fun a =>
        linkChartVector (A.param i) a x+t • chartPartial a H x)).det /
          Real.sqrt (linkChartMetric (A.param i) x).det
      Real.sqrt (linkChartMetric (A.param i) x).det * deriv (deriv area) 0 ∂(volume : Measure (Vec l))) =
      ((k:ℝ)-1) * ‖b‖^2 + (r^2)⁻¹ *
        ∫ θ, ⟪((simonNegativeLinkJacobi A hs h).val θ).val,(h.val θ).val⟫_ℝ ∂A.riemannianVolume := by
  intro W
  refine (integral_modelAngularNormalArea_hessian A hmin W).trans ?_
  change (∫ θ, ⟪(W.val θ).val,((simonNegativeLinkJacobi A hs W).val θ).val⟫_ℝ ∂A.riemannianVolume) = _
  rw [← inner_smoothLinkSobolev_zero A hs W (simonNegativeLinkJacobi A hs W),
    ← inner_smoothLinkSobolev_zero A hs (simonNegativeLinkJacobi A hs h) h]
  exact dividedSection_jacobi_inner A hs hmin b h hh r

end
end Schauder.Analyticity
