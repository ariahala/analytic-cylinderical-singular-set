import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# Analytic dependence of the normal projection

The chart expression for spherical mean curvature uses the orthogonal
complement of the span of the radial and chart tangent vectors. Its
projection is analytic in the operator with those vectors as columns.
-/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter
open scoped Topology

/-- The projection onto the orthogonal complement of the range depends
analytically on an injective operator out of a finite-dimensional real inner
product space. -/
theorem analyticAt_starProjection_orthogonal_range
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {B : E →L[ℝ] V} (hB : Function.Injective B) :
    AnalyticAt ℝ (fun A : E →L[ℝ] V => A.rangeᗮ.starProjection) B := by
  let gram (A : E →L[ℝ] V) := adjoint A ∘L A
  have hAdjoint : AnalyticAt ℝ (fun A : E →L[ℝ] V => adjoint A) B := by
    let adj : (E →L[ℝ] V) →L[ℝ] (V →L[ℝ] E) := adjointRealCLM
    have hAdj : (fun A : E →L[ℝ] V => adjoint A) = ⇑adj :=
      funext fun A => (adjointRealCLM_apply A).symm
    rw [hAdj]
    exact adj.analyticAt B
  have hGram : AnalyticAt ℝ gram B :=
    ((compL ℝ E V E).analyticAt_bilinear (adjoint B, B)).comp₂ hAdjoint analyticAt_id
  have hUnit : IsUnit (gram B) := (isUnit_adjoint_comp_self_iff B).2 hB
  have hInverse : AnalyticAt ℝ (fun A => Ring.inverse (gram A)) B := by
    have h : AnalyticAt ℝ Ring.inverse (gram B) := by
      simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜 := ℝ) hUnit.unit)
    exact h.comp hGram
  let leftInverse (A : E →L[ℝ] V) := Ring.inverse (gram A) ∘L adjoint A
  have hLeftInverse : AnalyticAt ℝ leftInverse B :=
    ((compL ℝ V E E).analyticAt_bilinear (Ring.inverse (gram B), adjoint B)).comp₂ hInverse hAdjoint
  have hProjection : AnalyticAt ℝ (fun A : E →L[ℝ] V => A ∘L leftInverse A) B :=
    ((compL ℝ V E V).analyticAt_bilinear (B, leftInverse B)).comp₂ analyticAt_id hLeftInverse
  have hIdentity : AnalyticAt ℝ (fun _ : E →L[ℝ] V => (1 : V →L[ℝ] V)) B := analyticAt_const
  refine (hIdentity.sub hProjection).congr ?_
  filter_upwards [ContinuousLinearMap.isOpen_injective.mem_nhds hB] with A hA
  change 1 - A ∘L leftInverse A = A.rangeᗮ.starProjection
  simp only [leftInverse, gram, Submodule.starProjection_orthogonal',
    starProjection_range_eq ((isUnit_adjoint_comp_self_iff A).2 hA)]

end Schauder.Analyticity
