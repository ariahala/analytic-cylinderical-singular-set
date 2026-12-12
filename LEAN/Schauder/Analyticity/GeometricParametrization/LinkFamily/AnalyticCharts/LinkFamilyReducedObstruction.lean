import Mathlib.Analysis.Analytic.Constructions
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyObstruction

/-!
# Integrating curves on the implicit graph

Local uniqueness for the complementary equation places the integrating curves on the analytic
graph. Their projected tangent directions then force the full equation to vanish on that graph.
-/

namespace Schauder.Analyticity

open Filter
open scoped Topology

variable {E X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {F : E × X → Y} (P : Y →L[ℝ] Z) {H : E → X}
  (hF : AnalyticAt ℝ F 0) (hH : AnalyticAt ℝ H 0) (hH₀ : H 0 = 0)
  (hprojected : ∀ᶠ p in 𝓝 (0 : E × X), P (F p) = 0 ↔ p.2 = H p.1)
  (hcurves : ∀ v : E, ∃ (b : ℝ → E) (w : ℝ → X),
    b 0 = 0 ∧ HasDerivAt b v 0 ∧ Tendsto w (𝓝 0) (𝓝 0) ∧ ∀ᶠ t in 𝓝 0, F (b t, w t) = 0)

include P hF hH hH₀ hprojected hcurves

/-- If small solutions of the complementary equation are the graph of an analytic map, and the
full equation has local solution curves tangent to every parameter direction, then the full
equation vanishes on the graph near zero. -/
theorem eventually_zero_on_implicit_graph_of_curves :
    ∀ᶠ b in 𝓝 0, F (b, H b) = 0 := by
  have hreduced : AnalyticAt ℝ (fun b : E => F (b, H b)) 0 := by
    apply AnalyticAt.fun_comp_of_eq hF (analyticAt_id.prod hH)
    rw [id_eq, hH₀]
    rfl
  apply analytic_eventually_zero_of_curves hreduced
  intro v
  obtain ⟨b, w, hb₀, hb, hw, hzero⟩ := hcurves v
  have hblim : Tendsto b (𝓝 0) (𝓝 0) := hb₀ ▸ hb.continuousAt
  have hlim : Tendsto (fun t => (b t, w t)) (𝓝 0) (𝓝 (0 : E × X)) :=
    hblim.prodMk_nhds hw
  refine ⟨b, hb₀, hb, ?_⟩
  filter_upwards [hlim.eventually hprojected, hzero] with t ht hFt
  have hwEq : w t = H (b t) := ht.mp (by rw [hFt, map_zero])
  rw [← hwEq]
  exact hFt

/-- Under the integrating-curve hypothesis, the full equation has exactly the same small
solutions as the complementary equation. -/
theorem eventually_zero_iff_eq_implicit_graph_of_curves :
    ∀ᶠ p in 𝓝 (0 : E × X), F p = 0 ↔ p.2 = H p.1 := by
  have hgraph := eventually_zero_on_implicit_graph_of_curves P hF hH hH₀ hprojected hcurves
  have hfst : Tendsto (Prod.fst : E × X → E) (𝓝 (0 : E × X)) (𝓝 (0 : E)) :=
    continuous_fst.tendsto _
  filter_upwards [hprojected, hfst.eventually hgraph] with p hp hg
  refine ⟨fun h ↦ hp.mp (by rw [h, map_zero]), ?_⟩
  intro hp₂
  rwa [← hp₂] at hg

end Schauder.Analyticity
