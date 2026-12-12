import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartDerivative
import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartLinear
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderChartProduct
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMeanCurvatureJets

/-! # Higher Hölder chart jets and projected curvature contraction -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti TopologicalSpace ContinuousLinearMap
open scoped NNReal ContDiff Topology InnerProductSpace

noncomputable section

variable {l d k : ℕ} {α : ℝ≥0} {Ω : Opens (Vec l)}

/-- Evaluate the first derivative field in one coordinate direction. -/
def higherHolderChartPartialL (a : Fin l) :
    CkHolderSpaceOn (k + 1) α Ω (Vec d) →L[ℝ] CkHolderSpaceOn k α Ω (Vec d) :=
  (chartHolderCompLeftL (ContinuousLinearMap.apply ℝ (Vec d) (EuclideanSpace.single a 1))).comp chartFDerivL

/-- Evaluation of the partial derivative field gives the actual chart partial. -/
theorem higherHolderChartPartialL_apply (a : Fin l) (f : CkHolderSpaceOn (k + 1) α Ω (Vec d))
    {g : Vec l → Vec d} (hg : ∀ q : Ω, g q = f q) (q : Ω) :
    higherHolderChartPartialL a f q = chartPartial a g q := by
  simp only [higherHolderChartPartialL, ContinuousLinearMap.comp_apply, chartHolderCompLeftL_apply,
    chartFDerivL_apply_of_rep f hg, ContinuousLinearMap.apply_apply, chartPartial]

/-- Extract the two iterated coordinate derivatives by two bounded
first derivative maps. -/
def higherHolderChartHessianL (a b : Fin l) :
    CkHolderSpaceOn (k + 2) α Ω (Vec d) →L[ℝ] CkHolderSpaceOn k α Ω (Vec d) :=
  (higherHolderChartPartialL a).comp (higherHolderChartPartialL b)

/-- Evaluation of the iterated height derivative is the ambient Hessian entry. -/
theorem higherHolderChartHessianL_apply (a b : Fin l) (f : CkHolderSpaceOn (k + 2) α Ω (Vec d))
    {g : Vec l → Vec d} (hg : ∀ q : Ω, g q = f q) (q : Ω) :
    higherHolderChartHessianL a b f q = chartPartial a (chartPartial b g) q := by
  change higherHolderChartPartialL a (higherHolderChartPartialL b f) q = _
  exact higherHolderChartPartialL_apply a _ (fun p => (higherHolderChartPartialL_apply b f hg p).symm) q

private theorem higherHolderChart_sum_apply {I : Type*} (s : Finset I)
    (f : I → CkHolderSpaceOn k α Ω (Vec d)) (p : Ω) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := map_sum (chartHolderEvalL p) f s

/-- The higher Hölder curvature contraction of the two-jet has the same
order as its Hessian and projection coefficients. -/
def projectedChartHigherHolderCurvatureOfCoefficients
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (P₀ : CkHolderSpaceOn k α Ω (Vec d →L[ℝ] Vec d))
    (gInv : Fin l → Fin l → CkHolderSpaceOn k α Ω ℝ)
    (Q : CkHolderSpaceOn k α Ω (Vec d →L[ℝ] Vec d))
    (Hess : Fin l → Fin l → CkHolderSpaceOn k α Ω (Vec d)) : CkHolderSpaceOn k α Ω (Vec d) :=
  let applyChart := holderChartBilinearL (ContinuousLinearMap.id ℝ (Vec d →L[ℝ] Vec d)) hconv hα
  let smulChart := holderChartBilinearL (lsmul ℝ ℝ (E := Vec d)) hconv hα
  applyChart P₀ (∑ a, ∑ b, smulChart (gInv a b) (applyChart Q (Hess a b)))

/-- The higher Hölder curvature contraction evaluates to the pointwise
original-normal projection of the two-jet curvature. -/
theorem projectedChartHigherHolderCurvatureOfCoefficients_apply_eq_of_jet
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (P₀ : CkHolderSpaceOn k α Ω (Vec d →L[ℝ] Vec d))
    (gInv : Fin l → Fin l → CkHolderSpaceOn k α Ω ℝ)
    (Q : CkHolderSpaceOn k α Ω (Vec d →L[ℝ] Vec d))
    (Hess : Fin l → Fin l → CkHolderSpaceOn k α Ω (Vec d)) (p : Ω) (J : SphericalChartTwoJet l d)
    (hg : ∀ a b, gInv a b p = (Matrix.gram ℝ (fun j : Fin l => J.1.2 (EuclideanSpace.single j 1)))⁻¹ a b)
    (hQ : Q p = (sphericalChartRadialDifferential l d J.1).rangeᗮ.starProjection)
    (hH : ∀ a b, Hess a b p = J.2 a b) :
    projectedChartHigherHolderCurvatureOfCoefficients hconv hα P₀ gInv Q Hess p =
      P₀ p (sphericalChartMeanCurvatureOfJet J) := by
  simp only [projectedChartHigherHolderCurvatureOfCoefficients, holderChartBilinearL_apply,
    ContinuousLinearMap.id_apply, higherHolderChart_sum_apply, ContinuousLinearMap.lsmul_apply,
    sphericalChartMeanCurvatureOfJet, hg, hQ, hH]

/-- The higher Hölder curvature contraction varies analytically with the
inverse metric, projection, and Hessian. -/
theorem analyticAt_projectedChartHigherHolderCurvatureOfCoefficients {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (P₀ : CkHolderSpaceOn k α Ω (Vec d →L[ℝ] Vec d))
    (gInv : E → Fin l → Fin l → CkHolderSpaceOn k α Ω ℝ)
    (Q : E → CkHolderSpaceOn k α Ω (Vec d →L[ℝ] Vec d))
    (Hess : E → Fin l → Fin l → CkHolderSpaceOn k α Ω (Vec d))
    (hg : ∀ a b, AnalyticAt ℝ (fun w => gInv w a b) z) (hQ : AnalyticAt ℝ Q z)
    (hH : ∀ a b, AnalyticAt ℝ (fun w => Hess w a b) z) :
    AnalyticAt ℝ (fun w => projectedChartHigherHolderCurvatureOfCoefficients hconv hα P₀
      (gInv w) (Q w) (Hess w)) z := by
  let app := holderChartBilinearL (k := k) (ContinuousLinearMap.id ℝ (Vec d →L[ℝ] Vec d)) hconv hα
  let smul := holderChartBilinearL (k := k) (lsmul ℝ ℝ (E := Vec d)) hconv hα
  apply ((app P₀).analyticAt _).comp
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  exact (smul.analyticAt_bilinear (gInv z a b, app (Q z) (Hess z a b))).comp₂ (hg a b)
    ((app.analyticAt_bilinear (Q z, Hess z a b)).comp₂ hQ (hH a b))

end

end Schauder.Analyticity
