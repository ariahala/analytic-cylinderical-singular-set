import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureOfHeightJet
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightChartJets

/-! Analyticity of the local curvature formula on a Hölder chart height space. -/

namespace Schauder.Analyticity

open TauCeti TopologicalSpace
open scoped NNReal

noncomputable section

variable {X : Type*} [MetricSpace X] {α : ℝ≥0} {l d : ℕ} {Ω : Opens (Vec l)}

/-- Restrict a `C^{2,α}` chart height and its derivative fields to the compact
evaluation domain, add the reference chart jets, and form projected curvature. -/
def projectedChartMeanCurvatureOfCkHolderHeight
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1) (ι : X → Ω) (hι : LipschitzWith 1 ι)
    (P₀ : HolderSpace α X (Vec d →L[ℝ] Vec d)) (x₀ : HolderSpace α X (Vec d))
    (G₀ : Fin l → HolderSpace α X (Vec d)) (H₀ : Fin l → Fin l → HolderSpace α X (Vec d))
    (v : CkHolderSpaceOn 2 α Ω (Vec d)) : HolderSpace α X (Vec d) :=
  let restrict := HolderSpace.compLipschitzL (α := α) (Y := Vec d) ι hι
  projectedChartMeanCurvatureOfHolderHeightJet P₀ x₀
    (restrict (holderHeightChartValueL hconv hα v))
    (fun a => G₀ a + restrict (holderHeightChartPartialL hconv hα a v))
    (fun a b => H₀ a b + restrict (holderHeightChartHessianL a b v))

/-- At regular reference chart jets, projected curvature on the compact
evaluation domain is analytic at zero in the `C^{2,α}` norm of the height. -/
theorem analyticAt_projectedChartMeanCurvatureOfCkHolderHeight_zero
    [CompactSpace X] [Nonempty X]
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1) (hα₀ : 0 < α)
    (ι : X → Ω) (hι : LipschitzWith 1 ι)
    (P₀ : HolderSpace α X (Vec d →L[ℝ] Vec d)) (x₀ : HolderSpace α X (Vec d))
    (G₀ : Fin l → HolderSpace α X (Vec d)) (H₀ : Fin l → Fin l → HolderSpace α X (Vec d))
    (hT : ∀ x : X, (Matrix.gram ℝ (fun a : Fin l =>
      holderSphericalNormalizationFirstChartJet 1 x₀ (G₀ a) x)).det ≠ 0)
    (hAug : ∀ x : X, (Matrix.gram ℝ (Fin.cons (x₀ x) (fun a : Fin l =>
      holderSphericalNormalizationFirstChartJet 1 x₀ (G₀ a) x))).det ≠ 0) :
    AnalyticAt ℝ (projectedChartMeanCurvatureOfCkHolderHeight hconv hα ι hι P₀ x₀ G₀ H₀) 0 := by
  let R := HolderSpace.compLipschitzL (α := α) (Y := Vec d) ι hι
  let V := R.comp (holderHeightChartValueL hconv hα)
  let D (a : Fin l) := R.comp (holderHeightChartPartialL hconv hα a)
  let D₂ (a b : Fin l) := R.comp (holderHeightChartHessianL a b)
  let G (v : CkHolderSpaceOn 2 α Ω (Vec d)) (a : Fin l) := G₀ a + D a v
  let H (v : CkHolderSpaceOn 2 α Ω (Vec d)) (a b : Fin l) := H₀ a b + D₂ a b v
  change AnalyticAt ℝ (fun v => projectedChartMeanCurvatureOfHolderHeightJet
    P₀ x₀ (V v) (G v) (H v)) 0
  refine analyticAt_projectedChartMeanCurvatureOfHolderHeightJet hα₀ P₀ x₀
    (v := V) (G := G) (H := H) (V.analyticAt 0) (map_zero V) ?_ ?_ ?_ ?_
  · intro a
    change AnalyticAt ℝ (fun v => G₀ a + D a v) 0
    exact analyticAt_const.add ((D a).analyticAt 0)
  · intro a b
    change AnalyticAt ℝ (fun v => H₀ a b + D₂ a b v) 0
    exact analyticAt_const.add ((D₂ a b).analyticAt 0)
  · simpa only [G, map_zero, add_zero] using hT
  · simpa only [G, map_zero, add_zero] using hAug

end

end Schauder.Analyticity
