import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHorizontalFrameSplit
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelAngularAreaModes
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelBaseVelocityEnergy

/-! # Full affine second variation on the model cone in its actual chart frame -/

namespace Schauder.Analyticity
open MeasureTheory Set
open scoped InnerProductSpace
open private sum_chartCellIntegral_eq_integral integrable_continuous_link from Schauder.Geometry.Link.Spectral.LinkOrderOneJacobiEnergy
open private integrableOn_weighted_chartPullback from Schauder.Geometry.Link.Jacobi.LinkJacobiRoughEnergy
noncomputable section
variable {l d k n : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)

/-- Actual relative Gram area, twice differentiated along simultaneous horizontal
base speeds and the angular derivative of a divided normal field. -/
def simonModelMixedGramHessian (Z : Γ → Point n →L[ℝ] Vec d) (W : SmoothNormalSection A)
    (i : Fin A.count) (x : Vec l) : ℝ :=
  let F := simonModelBaseAngularFrame (n := n) A i x
  let D := fderiv ℝ (fun q => (W.val (A.param i q)).val) x
  let H := simonModelBaseAngularSpeed (Z (A.param i x)) D
  deriv (deriv (fun t : ℝ => Real.sqrt (Matrix.gram ℝ (fun j => F j + t • H j)).det /
    Real.sqrt (Matrix.gram ℝ F).det)) 0

/-- The full affine Gram Hessian, integrated in the actual chart cells, splits
into the projected base speeds, degree-one angular mass, and high Jacobi pairing. -/
theorem integral_simonModelMixedGramHessian (hmin : is_minimal_spherical_link A)
    (Z : Γ → Point n →L[ℝ] Vec d)
    (hZ : ∀ j, Continuous (fun θ : Γ => (sphericalNormalFiber Γ θ).starProjection (Z θ (coordDir n j))))
    (b : linkDegreeOneSubspace A k) (h : SmoothNormalSection A)
    (hh : is_high_link_section A k (smoothLinkSobolev A hs 0 h)) (r : ℝ) :
    let W := simonModelDividedNormalSection A hs b h r
    (∑ i : Fin A.count, ∫ x in A.integrationCell i, Real.sqrt (linkChartMetric (A.param i) x).det *
        simonModelMixedGramHessian A Z W i x ∂(volume : Measure (Vec l))) =
      (∑ j, ∫ θ, ‖(sphericalNormalFiber Γ θ).starProjection (Z θ (coordDir n j))‖^2 ∂A.riemannianVolume) +
        (((k:ℝ)-1)*‖b‖^2 + (r^2)⁻¹ * ∫ θ, ⟪((simonNegativeLinkJacobi A hs h).val θ).val,
          (h.val θ).val⟫_ℝ ∂A.riemannianVolume) := by
  intro W
  let P (j : Fin (n+1)) (θ : Γ) := ‖(sphericalNormalFiber Γ θ).starProjection (Z θ (coordDir n j))‖^2
  let B (θ : Γ) := ∑ j, P j θ
  let g (i : Fin A.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param i) x).det
  let Q (i : Fin A.count) (x : Vec l) :=
    let U := fun y => (W.val (A.param i y)).val
    deriv (deriv (fun t : ℝ => Real.sqrt (Matrix.gram ℝ (fun a =>
       linkChartVector (A.param i) a x+t • chartPartial a U x)).det / g i x)) 0
  have hc : Continuous B := continuous_finsetSum _ fun j _ => (hZ j).norm.pow 2
  have hcell (i : Fin A.count) :
      (∫ x in A.integrationCell i, g i x * simonModelMixedGramHessian A Z W i x ∂(volume : Measure (Vec l))) =
        (∫ x in A.integrationCell i, g i x * B (A.param i x) ∂(volume : Measure (Vec l))) +
        ∫ x in A.integrationCell i, g i x * Q i x ∂(volume : Measure (Vec l)) := by
    rw [← integral_add (integrableOn_weighted_chartPullback A i B hc)
      (integrableOn_modelAngularNormalArea_hessian A hmin W i)]
    apply setIntegral_congr_fun (A.measurableSet_integrationCell i)
    intro x hx
    change g i x * simonModelMixedGramHessian A Z W i x = g i x * B (A.param i x) + g i x * Q i x
    rw [← mul_add]
    exact congrArg (g i x * ·) (deriv_deriv_modelHorizontalFrame_eq_index hmin i ⟨x,hx.1⟩ W (Z (A.param i x)))
  change (∑ i : Fin A.count, ∫ x in A.integrationCell i, g i x * simonModelMixedGramHessian A Z W i x) = _
  simp_rw [hcell]
  rw [Finset.sum_add_distrib]
  have hb : (∑ i : Fin A.count, ∫ x in A.integrationCell i, g i x * B (A.param i x)) =
      ∑ j, ∫ θ, P j θ ∂A.riemannianVolume :=
    (sum_chartCellIntegral_eq_integral A (integrable_continuous_link A hc)).trans
      (integral_finsetSum _ (fun j _ => (show Integrable (P j) A.riemannianVolume from integrable_continuous_link A ((hZ j).norm.pow 2))))
  rw [hb]
  apply congrArg ((∑ j, ∫ θ, P j θ ∂A.riemannianVolume) + ·)
  exact integral_modelAngularArea_modes A hs hmin b h hh r

end
end Schauder.Analyticity
