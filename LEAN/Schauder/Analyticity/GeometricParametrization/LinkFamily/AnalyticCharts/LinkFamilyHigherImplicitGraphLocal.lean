import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherImplicitGraph

/-! # The common-neighborhood implicit argument with local higher equations -/

namespace Schauder.Analyticity

open Filter
open scoped ContDiff Topology

variable {E X X' Y Y' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

/-- The higher implicit equation can be chosen separately at each parameter.
The low zero, local compatibility, and regularity for the low linearized
equation supply the high zero and the required high isomorphism. -/
theorem analyticAt_of_implicitGraph_of_solution_regular
    (i : X' →L[ℝ] X) (j : Y' →L[ℝ] Y) (hi : Function.Injective i) (hj : Function.Injective j)
    (F : E × X → Y) (F' : E × X' → Y') (V : E → X) (V' : E → X') (b : E)
    (hV : ∀ᶠ a in 𝓝 b, i (V' a) = V a)
    (hUnique : ∀ᶠ p in 𝓝 (b, V b), F p = 0 → p.2 = V p.1)
    (hcomm : ∀ᶠ p in 𝓝 (b, V' b), j (F' p) = F (p.1, i p.2))
    (hSol : F (b, V b) = 0) (hF : DifferentiableAt ℝ F (b, V b))
    (hF' : AnalyticAt ℝ F' (b, V' b))
    (hL : Function.Bijective ((fderiv ℝ F (b, V b)).comp (ContinuousLinearMap.inr ℝ E X)))
    (hregular : ∀ x y, (fderiv ℝ F (b, V b)) (0, x) = j y → ∃ x', i x' = x) :
    AnalyticAt ℝ V' b := by
  have hv := hV.self_of_nhds
  have hSol' : F' (b, V' b) = 0 := hj (by rw [map_zero, hcomm.self_of_nhds, hv, hSol])
  have hL' : ((fderiv ℝ F' (b, V' b)).comp (ContinuousLinearMap.inr ℝ E X')).IsInvertible := by
    refine isInvertible_of_intertwines_of_solution_regular i j hi hj
      ((fderiv ℝ F (b, V b)).comp (ContinuousLinearMap.inr ℝ E X)) _ hL ?_ hregular
    intro x'
    have hFbase : DifferentiableAt ℝ F (b, i (V' b)) := hv ▸ hF
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hv] using
      verticalFDeriv_intertwines_of_eventuallyEq i j F F' b (V' b)
        hFbase hF'.differentiableAt hcomm x'
  exact analyticAt_of_implicitGraph_of_injective i j hi F F' V V' b hV
    (hv ▸ hUnique) hcomm hSol' hF' hL'

end Schauder.Analyticity
