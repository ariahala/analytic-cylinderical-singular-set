import Mathlib.Analysis.Analytic.Constructions
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyHolderInverseMetric
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMeanCurvatureJets
import TauCeti.Analysis.Holder.Bilinear

/-! The curvature contraction acts analytically on the Hölder fields of
inverse metric coefficients, normal projections, and chart Hessians. -/

namespace Schauder.Analyticity

open TauCeti ContinuousLinearMap
open scoped BigOperators NNReal

noncomputable section

variable {X : Type*} [MetricSpace X] {α : ℝ≥0} {l d : ℕ}

/-- The projected spherical curvature contraction on bounded Hölder
coefficient fields. The original normal projection is fixed. -/
def projectedChartMeanCurvatureOfHolderCoefficients
    (P₀ : HolderSpace α X (Vec d →L[ℝ] Vec d))
    (gInv : Fin l → Fin l → HolderSpace α X ℝ)
    (Q : HolderSpace α X (Vec d →L[ℝ] Vec d))
    (Hess : Fin l → Fin l → HolderSpace α X (Vec d)) : HolderSpace α X (Vec d) :=
  let applyField := (ContinuousLinearMap.id ℝ (Vec d →L[ℝ] Vec d)).compHolder₂ (α := α) (X := X)
  let smulField := (lsmul ℝ ℝ (E := Vec d)).compHolder₂ (α := α) (X := X)
  applyField P₀ (∑ a : Fin l, ∑ b : Fin l, smulField (gInv a b) (applyField Q (Hess a b)))

/-- Evaluation at a point gives the usual chart contraction and projection. -/
theorem projectedChartMeanCurvatureOfHolderCoefficients_apply
    (P₀ : HolderSpace α X (Vec d →L[ℝ] Vec d))
    (gInv : Fin l → Fin l → HolderSpace α X ℝ)
    (Q : HolderSpace α X (Vec d →L[ℝ] Vec d))
    (Hess : Fin l → Fin l → HolderSpace α X (Vec d)) (x : X) :
    projectedChartMeanCurvatureOfHolderCoefficients P₀ gInv Q Hess x =
      P₀ x (∑ a : Fin l, ∑ b : Fin l, gInv a b x • Q x (Hess a b x)) := by
  simp [projectedChartMeanCurvatureOfHolderCoefficients]

/-- The Hölder curvature contraction agrees with the pointwise two-jet formula
as soon as the supplied coefficients agree with those of the chart jet. -/
theorem projectedChartMeanCurvatureOfHolderCoefficients_apply_eq_of_jet
    (P₀ : HolderSpace α X (Vec d →L[ℝ] Vec d))
    (gInv : Fin l → Fin l → HolderSpace α X ℝ)
    (Q : HolderSpace α X (Vec d →L[ℝ] Vec d))
    (Hess : Fin l → Fin l → HolderSpace α X (Vec d)) (x : X) (J : SphericalChartTwoJet l d)
    (hg : ∀ a b, gInv a b x = (Matrix.gram ℝ (fun j : Fin l => J.1.2 (EuclideanSpace.single j 1)))⁻¹ a b)
    (hQ : Q x = (sphericalChartRadialDifferential l d J.1).rangeᗮ.starProjection)
    (hH : ∀ a b, Hess a b x = J.2 a b) :
    projectedChartMeanCurvatureOfHolderCoefficients P₀ gInv Q Hess x =
      P₀ x (sphericalChartMeanCurvatureOfJet J) := by
  simp only [projectedChartMeanCurvatureOfHolderCoefficients_apply,
    sphericalChartMeanCurvatureOfJet, hg, hQ, hH]

/-- The projected curvature depends analytically on analytic Hölder fields
of inverse metrics, moving projectors, and coordinate Hessians. -/
theorem analyticAt_projectedChartMeanCurvatureOfHolderCoefficients {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    (P₀ : HolderSpace α X (Vec d →L[ℝ] Vec d))
    {gInv : E → Fin l → Fin l → HolderSpace α X ℝ}
    {Q : E → HolderSpace α X (Vec d →L[ℝ] Vec d)}
    {Hess : E → Fin l → Fin l → HolderSpace α X (Vec d)}
    (hg : ∀ a b, AnalyticAt ℝ (fun w => gInv w a b) z) (hQ : AnalyticAt ℝ Q z)
    (hH : ∀ a b, AnalyticAt ℝ (fun w => Hess w a b) z) :
    AnalyticAt ℝ (fun w => projectedChartMeanCurvatureOfHolderCoefficients P₀
      (gInv w) (Q w) (Hess w)) z := by
  let applyField := (ContinuousLinearMap.id ℝ (Vec d →L[ℝ] Vec d)).compHolder₂ (α := α) (X := X)
  let smulField := (lsmul ℝ ℝ (E := Vec d)).compHolder₂ (α := α) (X := X)
  let trace (w : E) := ∑ a : Fin l, ∑ b : Fin l, smulField (gInv w a b) (applyField (Q w) (Hess w a b))
  have hTrace : AnalyticAt ℝ trace z := by
    refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ => ?_
    exact (smulField.analyticAt_bilinear (gInv z a b, applyField (Q z) (Hess z a b))).comp₂ (hg a b)
      ((applyField.analyticAt_bilinear (Q z, Hess z a b)).comp₂ hQ (hH a b))
  exact ((applyField P₀).analyticAt (trace z)).comp hTrace

/-- On a compact chart at a regular tangent field, the Hölder curvature
contraction can compute its inverse metric directly from the tangent vectors.
The moving projector and Hessian enter as additional analytic fields. -/
theorem analyticAt_projectedChartMeanCurvatureOfHolderTangents {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompactSpace X] [Nonempty X] {z : E}
    (hα : 0 < α) (P₀ : HolderSpace α X (Vec d →L[ℝ] Vec d))
    {V : E → Fin l → HolderSpace α X (Vec d)}
    {Q : E → HolderSpace α X (Vec d →L[ℝ] Vec d)}
    {Hess : E → Fin l → Fin l → HolderSpace α X (Vec d)}
    (hV : AnalyticAt ℝ V z) (hReg : ∀ x : X, (Matrix.gram ℝ (fun a => V z a x)).det ≠ 0)
    (hQ : AnalyticAt ℝ Q z) (hH : ∀ a b, AnalyticAt ℝ (fun w => Hess w a b) z) :
    AnalyticAt ℝ (fun w => projectedChartMeanCurvatureOfHolderCoefficients P₀
      (fun a b => (holderChartGram (V w))⁻¹ a b) (Q w) (Hess w)) z := by
  refine analyticAt_projectedChartMeanCurvatureOfHolderCoefficients P₀ ?_ hQ hH
  intro a b
  exact (analyticAt_inverseHolderChartGram_apply hα (V z) hReg a b).comp (f := V) (x := z) hV

end

end Schauder.Analyticity
