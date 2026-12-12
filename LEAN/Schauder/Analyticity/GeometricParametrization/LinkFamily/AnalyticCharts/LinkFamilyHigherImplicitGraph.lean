import Mathlib.Analysis.Calculus.ImplicitContDiff
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyNormalizedImplicitGraph

/-! # Analytic implicit graphs in a stronger Banach norm

At each parameter, the implicit function theorem in the stronger space gives a
local branch. Uniqueness in the original space identifies this branch with
the given family, without assuming that the family is continuous in the
stronger norm. The original uniqueness neighborhood can be chosen before
the stronger space. -/

namespace Schauder.Analyticity

open Filter Set
open scoped ContDiff Topology

section LinearLift

variable {X X' Y Y' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

/-- An invertible operator on the weaker spaces remains invertible on the
stronger spaces if solutions with data in the stronger target gain the
required regularity. -/
theorem isInvertible_of_intertwines_of_solution_regular
    (i : X' →L[ℝ] X) (j : Y' →L[ℝ] Y) (hi : Function.Injective i) (hj : Function.Injective j)
    (L : X →L[ℝ] Y) (L' : X' →L[ℝ] Y') (hL : Function.Bijective L)
    (hcomm : ∀ x, j (L' x) = L (i x))
    (hregular : ∀ x y, L x = j y → ∃ x', i x' = x) :
    L'.IsInvertible := by
  have hInjective : Function.Injective L' := by
    intro x x' h
    apply hi (hL.1 _)
    rw [← hcomm x, ← hcomm x', h]
  have hSurjective : Function.Surjective L' := by
    intro y
    obtain ⟨x, hx⟩ := hL.2 (j y)
    obtain ⟨x', hx'⟩ := hregular x y hx
    refine ⟨x', hj ?_⟩
    rw [hcomm, hx', hx]
  exact ⟨ContinuousLinearEquiv.ofBijective L' (LinearMap.ker_eq_bot.mpr hInjective)
    (LinearMap.range_eq_top.mpr hSurjective), rfl⟩

end LinearLift

section AnalyticLift

variable {E X X' Y Y' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

/-- An implicit branch constructed in a stronger norm agrees with a given
lift whenever the projected equation is locally unique in the weaker norm. -/
theorem analyticAt_of_implicitGraph_of_injective
    (i : X' →L[ℝ] X) (j : Y' →L[ℝ] Y) (hi : Function.Injective i)
    (F : E × X → Y) (F' : E × X' → Y') (V : E → X) (V' : E → X') (b : E)
    (hV : ∀ᶠ a in 𝓝 b, i (V' a) = V a)
    (hUnique : ∀ᶠ p in 𝓝 (b, i (V' b)), F p = 0 → p.2 = V p.1)
    (hcomm : ∀ᶠ p in 𝓝 (b, V' b), j (F' p) = F (p.1, i p.2))
    (hSol : F' (b, V' b) = 0) (hF : AnalyticAt ℝ F' (b, V' b))
    (hL : ((fderiv ℝ F' (b, V' b)).comp (ContinuousLinearMap.inr ℝ E X')).IsInvertible) :
    AnalyticAt ℝ V' b := by
  have hC : ContDiffAt ℝ ω F' (b, V' b) := hF.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let W := hC.implicitFunction hn hL
  have hWb : W b = V' b := hC.implicitFunction_apply_self hn hL
  have hW : AnalyticAt ℝ W b := (hC.contDiffAt_implicitFunction hn hL).analyticAt
  have hWhigh : Tendsto (fun a => (a, W a)) (𝓝 b) (𝓝 (b, V' b)) := by
    rw [← hWb]
    exact tendsto_id.prodMk_nhds hW.continuousAt.tendsto
  have hWlow : Tendsto (fun a => (a, i (W a))) (𝓝 b) (𝓝 (b, i (V' b))) := by
    rw [← hWb]
    exact tendsto_id.prodMk_nhds (i.continuous.continuousAt.comp hW.continuousAt).tendsto
  apply hW.congr
  filter_upwards [hV, hWhigh.eventually hcomm, hWlow.eventually hUnique,
    hC.eventually_apply_implicitFunction hn hL] with a hv hc hu hs
  have hz : F (a, i (W a)) = 0 := by
    rw [← hc, show F' (a, W a) = 0 from hs.trans hSol, map_zero]
  exact hi ((hu hz).trans hv.symm)

/-- Pointwise higher-norm implicit function theorems identify the original
family on a common open set. The lifted map therefore has higher-norm
analyticity on that entire set. -/
theorem analyticOnNhd_of_implicitGraph_of_injective
    (i : X' →L[ℝ] X) (j : Y' →L[ℝ] Y) (hi : Function.Injective i)
    (F : E × X → Y) (F' : E × X' → Y') (V : E → X) (V' : E → X') {U : Set E}
    (hU : IsOpen U) (hV : ∀ a ∈ U, i (V' a) = V a)
    (hUnique : ∀ b ∈ U, ∀ᶠ p in 𝓝 (b, V b), F p = 0 → p.2 = V p.1)
    (hcomm : ∀ b ∈ U, ∀ᶠ p in 𝓝 (b, V' b), j (F' p) = F (p.1, i p.2))
    (hSol : ∀ b ∈ U, F' (b, V' b) = 0) (hF : ∀ b ∈ U, AnalyticAt ℝ F' (b, V' b))
    (hL : ∀ b ∈ U, ((fderiv ℝ F' (b, V' b)).comp (ContinuousLinearMap.inr ℝ E X')).IsInvertible) :
    AnalyticOnNhd ℝ V' U := by
  intro b hb
  have hUn : ∀ᶠ a in 𝓝 b, a ∈ U := hU.mem_nhds hb
  have hVe : ∀ᶠ a in 𝓝 b, i (V' a) = V a := hUn.mono fun a ha => hV a ha
  have hu := hUnique b hb
  rw [← hV b hb] at hu
  exact analyticAt_of_implicitGraph_of_injective i j hi F F' V V' b hVe hu
    (hcomm b hb) (hSol b hb) (hF b hb) (hL b hb)

end AnalyticLift

section OriginalGraph

variable {E S T Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- On one open parameter neighborhood, the original projected graph is
analytic and its uniqueness holds in a neighborhood of each of its heights. -/
theorem IsNormalizedProjectedGraph.exists_open_projected_graph_neighborhood
    {π : S →L[ℝ] E} {I : E →L[ℝ] S} {M : S → T} {Q : T →L[ℝ] Y}
    {V : E → S} (h : IsNormalizedProjectedGraph π I M Q V) :
    ∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧ AnalyticOnNhd ℝ V U ∧
      (∀ b ∈ U, Q (M (V b)) = 0) ∧
      ∀ b ∈ U, ∀ᶠ s in 𝓝 (V b), Q (M s) = 0 ↔ s = V (π s) := by
  obtain ⟨O, hOsub, hO, hO₀⟩ :=
    mem_nhds_iff.mp (show {s : S | Q (M s) = 0 ↔ s = V (π s)} ∈ 𝓝 0 from h.unique)
  have ht := h.analyticAt.continuousAt.tendsto
  rw [h.zero] at ht
  have hVO : ∀ᶠ b in 𝓝 0, V b ∈ O := ht.eventually (hO.mem_nhds hO₀)
  have hgood : {b : E | V b ∈ O ∧ AnalyticAt ℝ V b ∧ Q (M (V b)) = 0} ∈ 𝓝 0 :=
    hVO.and (h.analyticAt.eventually_analyticAt.and h.projected)
  obtain ⟨U, hUsub, hU, hU₀⟩ := mem_nhds_iff.mp hgood
  refine ⟨U, hU, hU₀, fun b hb => (hUsub hb).2.1, fun b hb => (hUsub hb).2.2, ?_⟩
  intro b hb
  have hOn : ∀ᶠ s in 𝓝 (V b), s ∈ O := hO.mem_nhds (hUsub hb).1
  exact hOn.mono fun s hs => hOsub hs

end OriginalGraph

section CompatibleDerivatives

variable {E X X' Y Y' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

omit [CompleteSpace E] [CompleteSpace X'] [CompleteSpace Y'] in
/-- Compatibility of two implicit equations identifies their partial
derivatives in the complement variables. -/
theorem verticalFDeriv_intertwines_of_eventuallyEq
    (i : X' →L[ℝ] X) (j : Y' →L[ℝ] Y) (F : E × X → Y) (F' : E × X' → Y')
    (b : E) (x : X')
    (hF : DifferentiableAt ℝ F (b, i x)) (hF' : DifferentiableAt ℝ F' (b, x))
    (hcomm : ∀ᶠ p in 𝓝 (b, x), j (F' p) = F (p.1, i p.2)) (v : X') :
    j ((fderiv ℝ F' (b, x)) (0, v)) = (fderiv ℝ F (b, i x)) (0, i v) := by
  let B : E × X' →L[ℝ] E × X := (ContinuousLinearMap.fst ℝ E X').prod
    (i.comp (ContinuousLinearMap.snd ℝ E X'))
  have hB (p : E × X') : B p = (p.1, i p.2) := rfl
  have hleft := j.hasFDerivAt.comp (b, x) hF'.hasFDerivAt
  have hright := (show HasFDerivAt F (fderiv ℝ F (b, i x)) (B (b, x)) from
    hF.hasFDerivAt).comp (b, x) B.hasFDerivAt
  have heq : (fun p => j (F' p)) =ᶠ[𝓝 (b, x)] F ∘ B := by
    filter_upwards [hcomm] with p hp
    simpa only [Function.comp_apply, hB] using hp
  have hd := hleft.unique (hright.congr_of_eventuallyEq heq)
  exact congrArg (fun D : E × X' →L[ℝ] Y => D (0, v)) hd

/-- On the original graph's open parameter domain, solution regularity for its
linearized equation upgrades the family to a compatible higher implicit
equation. Both the higher zero equation and inverse are derived from the
weaker ones and compatibility. -/
theorem analyticOnNhd_of_implicitGraph_of_solution_regular
    (i : X' →L[ℝ] X) (j : Y' →L[ℝ] Y) (hi : Function.Injective i) (hj : Function.Injective j)
    (F : E × X → Y) (F' : E × X' → Y') (V : E → X) (V' : E → X') {U : Set E}
    (hU : IsOpen U) (hV : ∀ a ∈ U, i (V' a) = V a)
    (hUnique : ∀ b ∈ U, ∀ᶠ p in 𝓝 (b, V b), F p = 0 → p.2 = V p.1)
    (hcomm : ∀ b ∈ U, ∀ᶠ p in 𝓝 (b, V' b), j (F' p) = F (p.1, i p.2))
    (hSol : ∀ b ∈ U, F (b, V b) = 0)
    (hF : ∀ b ∈ U, DifferentiableAt ℝ F (b, V b))
    (hF' : ∀ b ∈ U, AnalyticAt ℝ F' (b, V' b))
    (hL : ∀ b ∈ U, Function.Bijective
      ((fderiv ℝ F (b, V b)).comp (ContinuousLinearMap.inr ℝ E X)))
    (hregular : ∀ b ∈ U, ∀ x y, (fderiv ℝ F (b, V b)) (0, x) = j y → ∃ x', i x' = x) :
    AnalyticOnNhd ℝ V' U := by
  apply analyticOnNhd_of_implicitGraph_of_injective i j hi F F' V V' hU hV hUnique hcomm
  · intro b hb
    apply hj
    rw [map_zero, (hcomm b hb).self_of_nhds, hV b hb, hSol b hb]
  · exact hF'
  · intro b hb
    refine isInvertible_of_intertwines_of_solution_regular i j hi hj
      ((fderiv ℝ F (b, V b)).comp (ContinuousLinearMap.inr ℝ E X)) _ (hL b hb) ?_ (hregular b hb)
    intro x'
    have hFbase : DifferentiableAt ℝ F (b, i (V' b)) := by rw [hV b hb]; exact hF b hb
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hV b hb] using
      verticalFDeriv_intertwines_of_eventuallyEq i j F F' b (V' b)
        hFbase (hF' b hb).differentiableAt (hcomm b hb) x'

end CompatibleDerivatives

end Schauder.Analyticity
