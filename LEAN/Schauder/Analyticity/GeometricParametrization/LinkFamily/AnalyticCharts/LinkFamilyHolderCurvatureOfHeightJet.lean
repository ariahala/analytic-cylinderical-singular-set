import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvature
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyHolderNormalProjection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderNormalizedJet

/-! Analytic assembly of the projected curvature from bounded Hölder height jets. -/

namespace Schauder.Analyticity

open TauCeti ContinuousLinearMap
open scoped NNReal

noncomputable section

variable {X : Type*} [MetricSpace X] {α : ℝ≥0} {l d : ℕ}

/-- The position field of the spherical normal graph in the Hölder norm. -/
def holderNormalGraphPosition (x₀ v : HolderSpace α X (Vec d)) : HolderSpace α X (Vec d) :=
  (lsmul ℝ ℝ (E := Vec d)).compHolder₂ (holderNormalGraphScale v) (x₀ + v)

/-- The projected curvature of a bounded Hölder height jet. `G` and `H`
are the first and second derivatives of the displaced position `x₀ + v`
before normalization. -/
def projectedChartMeanCurvatureOfHolderHeightJet
    (P₀ : HolderSpace α X (Vec d →L[ℝ] Vec d)) (x₀ v : HolderSpace α X (Vec d))
    (G : Fin l → HolderSpace α X (Vec d)) (H : Fin l → Fin l → HolderSpace α X (Vec d)) :
    HolderSpace α X (Vec d) :=
  let c := holderNormalGraphScale v
  let Y := x₀ + v
  let T (a : Fin l) := holderSphericalNormalizationFirstChartJet c Y (G a)
  let K (a b : Fin l) := holderSphericalNormalizationSecondChartJet c Y (G a) (G b) (H a b)
  let Q := holderChartNormalProjection (Fin.cons (holderNormalGraphPosition x₀ v) T)
  projectedChartMeanCurvatureOfHolderCoefficients P₀ (fun a b => (holderChartGram T)⁻¹ a b) Q K

/-- The Hölder curvature of a regular chart depends analytically on the
supplied height, first derivative, and second derivative fields. The two
Gram conditions are for the normalized tangent and radial-tangent frames
at the base chart. -/
theorem analyticAt_projectedChartMeanCurvatureOfHolderHeightJet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompactSpace X] [Nonempty X] {z : E}
    (hα : 0 < α) (P₀ : HolderSpace α X (Vec d →L[ℝ] Vec d)) (x₀ : HolderSpace α X (Vec d))
    {v : E → HolderSpace α X (Vec d)} {G : E → Fin l → HolderSpace α X (Vec d)}
    {H : E → Fin l → Fin l → HolderSpace α X (Vec d)}
    (hv : AnalyticAt ℝ v z) (hv₀ : v z = 0)
    (hG : ∀ a, AnalyticAt ℝ (fun w => G w a) z)
    (hH : ∀ a b, AnalyticAt ℝ (fun w => H w a b) z)
    (hT : ∀ x : X, (Matrix.gram ℝ (fun a : Fin l =>
      holderSphericalNormalizationFirstChartJet 1 x₀ (G z a) x)).det ≠ 0)
    (hAug : ∀ x : X, (Matrix.gram ℝ (Fin.cons (x₀ x) (fun a : Fin l =>
      holderSphericalNormalizationFirstChartJet 1 x₀ (G z a) x))).det ≠ 0) :
    AnalyticAt ℝ (fun w => projectedChartMeanCurvatureOfHolderHeightJet
      P₀ x₀ (v w) (G w) (H w)) z := by
  let T (w : E) (a : Fin l) :=
    holderSphericalNormalizationFirstChartJet (holderNormalGraphScale (v w)) (x₀ + v w) (G w a)
  let K (w : E) (a b : Fin l) := holderSphericalNormalizationSecondChartJet
    (holderNormalGraphScale (v w)) (x₀ + v w) (G w a) (G w b) (H w a b)
  let A (w : E) : Fin (l + 1) → HolderSpace α X (Vec d) :=
    Fin.cons (holderNormalGraphPosition x₀ (v w)) (T w)
  have hPosition : AnalyticAt ℝ (fun w => holderNormalGraphPosition x₀ (v w)) z := by
    unfold holderNormalGraphPosition
    let M := (lsmul ℝ ℝ (E := Vec d)).compHolder₂ (α := α) (X := X)
    have hc : AnalyticAt ℝ (fun w => holderNormalGraphScale (v w)) z :=
      analyticAt_holderNormalGraphScale_zero.comp_of_eq (f := v) (x := z) hv hv₀
    have hY : AnalyticAt ℝ (fun w : E => x₀ + v w) z := analyticAt_const.add hv
    exact (M.analyticAt_bilinear (holderNormalGraphScale (v z), x₀ + v z)).comp₂
      (f := fun w : E => holderNormalGraphScale (v w)) (g := fun w : E => x₀ + v w) (x := z) hc hY
  have hFirst (a : Fin l) : AnalyticAt ℝ (fun w => T w a) z :=
    (analyticAt_holderNormalizedNormalGraphJets x₀ hv hv₀ (hG a) (hG a) (hH a a)).1
  have hSecond (a b : Fin l) : AnalyticAt ℝ (fun w => K w a b) z :=
    (analyticAt_holderNormalizedNormalGraphJets x₀ hv hv₀ (hG a) (hG b) (hH a b)).2
  have hFrame : AnalyticAt ℝ A z := by
    apply AnalyticAt.pi
    intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · simpa only [A, Fin.cons_zero] using hPosition
    · simpa only [A, Fin.cons_succ] using hFirst b
  have hReg : ∀ x : X, (Matrix.gram ℝ (fun a => T z a x)).det ≠ 0 := by
    simpa only [T, hv₀, add_zero, holderNormalGraphScale_zero] using hT
  have hAugReg : ∀ x : X, (Matrix.gram ℝ (fun a => A z a x)).det ≠ 0 := by
    intro x
    have he : (fun a => A z a x) = Fin.cons (x₀ x)
        (fun a => holderSphericalNormalizationFirstChartJet 1 x₀ (G z a) x) := by
      funext a
      refine Fin.cases ?_ (fun b => ?_) a
      · simp [A, holderNormalGraphPosition, hv₀]
      · simp [A, T, hv₀]
    rw [he]
    exact hAug x
  have hProjector : AnalyticAt ℝ (fun w => holderChartNormalProjection (A w)) z :=
    (analyticAt_holderChartNormalProjection hα (A z) hAugReg).comp (f := A) (x := z) hFrame
  exact analyticAt_projectedChartMeanCurvatureOfHolderTangents hα P₀
    (AnalyticAt.pi hFirst) hReg hProjector hSecond

end

end Schauder.Analyticity
