import Schauder.Analyticity.Foundations.ModelCone.RegularChartProjectionContinuity
import Schauder.Analyticity.Foundations.ModelCone.RegularChartTangentPlane

/-! # The tangent-plane field on a regular locus -/

namespace Schauder.Analyticity

open MeasureTheory Set

variable {D : ℕ}

/-- On the smooth locus of an arbitrary set the ambient tangent-plane projection
is continuous in operator norm. -/
theorem continuousOn_tangentProjection_regularSet (N : ℕ) (S : Set (Vec D)) :
    ContinuousOn (tangentProjection S) (regularSet N S) := by
  apply continuousOn_regularSet_of_chart
  intro e hs hi
  have h1 : ContDiffOn ℝ 1 (fun a => (e a).val) e.source := hs 1
  apply (continuousOn_chartFDeriv_starProjection e h1 hi).congr
  intro a ha
  exact tangentProjection_eq_chartFDeriv_starProjection e ha
    (h1.contDiffAt (e.open_source.mem_nhds ha)) (hi a ha)

/-- The plane field is measurable almost everywhere for Hausdorff area on
the regular part of a closed set. -/
theorem aemeasurable_tangentProjection_restrict_regularSet (N : ℕ) {S : Set (Vec D)}
    (hS : IsClosed S) :
    AEMeasurable (tangentProjection S) ((hausdorffArea N).restrict (regularSet N S)) :=
  (continuousOn_tangentProjection_regularSet N S).aemeasurable
    (measurableSet_regularSet N hS.measurableSet)

/-- The map defining the multiplicity-one surface varifold is measurable
almost everywhere for its underlying area measure. -/
theorem aemeasurable_position_tangentProjection_restrict_regularSet (N : ℕ) {S : Set (Vec D)}
    (hS : IsClosed S) :
    AEMeasurable (fun x => (x, tangentProjection S x))
      ((hausdorffArea N).restrict (regularSet N S)) :=
  aemeasurable_id.prodMk (aemeasurable_tangentProjection_restrict_regularSet N hS)

end Schauder.Analyticity
