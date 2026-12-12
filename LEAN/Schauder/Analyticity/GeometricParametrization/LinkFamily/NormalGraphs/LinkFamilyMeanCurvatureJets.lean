import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartNormalProjection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyInverseMetric
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyProjectedMeanCurvature

/-!
# Analytic spherical mean curvature as a function of chart jets

The finite-dimensional formula depends analytically on the position and
first derivative of a regular spherical chart and linearly on its Hessian.
-/

namespace Schauder.Analyticity

open scoped BigOperators InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Position, first derivative, and ambient coordinate Hessian of a chart. -/
abbrev SphericalChartTwoJet (l d : ℕ) :=
  (Vec d × (Vec l →L[ℝ] Vec d)) × (Fin l → Fin l → Vec d)

/-- The coordinate two-jet of a spherical parametrization. -/
def sphericalChartTwoJet (x : Vec l → Γ) (p : Vec l) : SphericalChartTwoJet l d :=
  (((x p).val, fderiv ℝ (fun q => (x q).val) p), fun a b => chartPartial a (linkChartVector x b) p)

/-- The spherical mean-curvature formula in terms of the two-jet. -/
def sphericalChartMeanCurvatureOfJet (J : SphericalChartTwoJet l d) : Vec d :=
  let g := Matrix.gram ℝ (fun a : Fin l => J.1.2 (EuclideanSpace.single a 1))
  let P := (sphericalChartRadialDifferential l d J.1).rangeᗮ.starProjection
  ∑ a : Fin l, ∑ b : Fin l, g⁻¹ a b • P (J.2 a b)

/-- The two-jet formula agrees with the geometric chart curvature. -/
theorem sphericalChartMeanCurvatureOfJet_eq (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    sphericalChartMeanCurvatureOfJet (sphericalChartTwoJet (A.param i) p) =
      (sphericalChartMeanCurvature (A.param i) p).val := by
  have hP := congrArg (fun W : Submodule ℝ (Vec d) => W.starProjection)
    (sphericalNormalFiber_eq_orthogonal_radialChartDerivative A hp)
  rw [coe_sphericalChartMeanCurvature]
  unfold sphericalChartMeanCurvatureOfJet sphericalChartTwoJet
  dsimp only
  rw [← hP]
  all_goals rfl

set_option maxHeartbeats 600000 in
/-- The finite-dimensional mean-curvature expression is analytic at the
two-jet of a regular unit-sphere chart. -/
theorem analyticAt_sphericalChartMeanCurvatureOfJet (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) :
    AnalyticAt ℝ sphericalChartMeanCurvatureOfJet (sphericalChartTwoJet (A.param i) p) := by
  let J := sphericalChartTwoJet (A.param i) p
  let X (z : SphericalChartTwoJet l d) (a : Fin l) := z.1.2 (EuclideanSpace.single a 1)
  have hfst : AnalyticAt ℝ (fun z : SphericalChartTwoJet l d => z.1) J := analyticAt_fst
  have hsnd : AnalyticAt ℝ (fun z : Vec d × (Vec l →L[ℝ] Vec d) => z.2) J.1 := analyticAt_snd
  have hD : AnalyticAt ℝ (fun z : SphericalChartTwoJet l d => z.1.2) J := hsnd.comp hfst
  have hX : AnalyticAt ℝ X J := by
    refine AnalyticAt.pi fun a => ?_
    let e : (Vec l →L[ℝ] Vec d) →L[ℝ] Vec d :=
      ContinuousLinearMap.apply ℝ (Vec d) (EuclideanSpace.single a 1)
    exact (e.analyticAt J.1.2).comp_of_eq hD rfl
  have hP : AnalyticAt ℝ (fun z : SphericalChartTwoJet l d =>
      (sphericalChartRadialDifferential l d z.1).rangeᗮ.starProjection) J :=
    (analyticAt_sphericalChartNormalProjection J.1.1 J.1.2 (hsphere (A.param i p))
      (A.regular_param i p hp) (A.inner_chartDerivative_radial_eq_zero hsphere hp)).comp_of_eq hfst rfl
  have hH (a b : Fin l) : AnalyticAt ℝ (fun z : SphericalChartTwoJet l d => z.2 a b) J := by
    let row : (Fin l → Fin l → Vec d) →L[ℝ] (Fin l → Vec d) := ContinuousLinearMap.proj (R := ℝ) a
    let entry : (Fin l → Vec d) →L[ℝ] Vec d := ContinuousLinearMap.proj (R := ℝ) b
    have hess : AnalyticAt ℝ (fun z : SphericalChartTwoJet l d => z.2) J := analyticAt_snd
    exact ((entry.comp row).analyticAt J.2).comp_of_eq hess rfl
  unfold sphericalChartMeanCurvatureOfJet
  refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ => ?_
  have hmetric : AnalyticAt ℝ (fun z : SphericalChartTwoJet l d => (Matrix.gram ℝ (X z))⁻¹ a b) J :=
    (analyticAt_inverseChartGram_apply A hp a b).comp_of_eq hX rfl
  have hterm : AnalyticAt ℝ (fun z : SphericalChartTwoJet l d =>
      (sphericalChartRadialDifferential l d z.1).rangeᗮ.starProjection (z.2 a b)) J :=
    ((ContinuousLinearMap.apply ℝ (Vec d)).analyticAt_bilinear
      (J.2 a b, (sphericalChartRadialDifferential l d J.1).rangeᗮ.starProjection)).comp₂ (hH a b) hP
  exact hmetric.fun_smul hterm

end

end Schauder.Analyticity
