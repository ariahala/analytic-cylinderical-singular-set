import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartInversion
import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartLinear
import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartSmooth
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderChartProduct
import Schauder.Geometry.Link.Charts.LinkCharts
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The normalized graph position in a higher Hölder chart -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti TopologicalSpace ContinuousLinearMap
open scoped NNReal ContDiff Topology InnerProductSpace

noncomputable section

variable {l d k : ℕ} {α : ℝ≥0} {Ω : Opens (Vec l)}

set_option maxHeartbeats 450000 in
/-- On a convex relatively compact chart, the normalization of a height
addition is analytic in the same Hölder norm near a smooth nonvanishing
base graph position. -/
theorem exists_analyticAt_normalizedChartPosition
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1) {K U : Set (Vec l)}
    (hΩK : (Ω : Set (Vec l)) ⊆ K) (hKU : K ⊆ U) (hK : IsCompact K)
    (hKconv : Convex ℝ K) (hU : IsOpen U)
    (X₀ W₀ : CkHolderSpaceOn k α Ω (Vec d)) (Y₀ : Vec l → Vec d)
    (hY₀ : ∀ q : Ω, Y₀ q = X₀ q + W₀ q)
    (hY : ContDiffOn ℝ (k + 1 : ℕ) Y₀ U) (hNe : ∀ q ∈ U, Y₀ q ≠ 0) :
    ∃ P : CkHolderSpaceOn k α Ω (Vec d) → CkHolderSpaceOn k α Ω (Vec d),
      AnalyticAt ℝ P W₀ ∧ ∀ᶠ W in 𝓝 W₀, ∀ q : Ω,
        P W q = ‖X₀ q + W q‖⁻¹ • (X₀ q + W q) := by
  let Y (W : CkHolderSpaceOn k α Ω (Vec d)) := X₀ + W
  let pinner := holderChartBilinearL (k := k) (innerSL ℝ (E := Vec d)) hconv hα
  let r (W : CkHolderSpaceOn k α Ω (Vec d)) := pinner (Y W) (Y W)
  let M := holderChartBilinearL (k := k) (ContinuousLinearMap.mul ℝ ℝ) hconv hα
  let ev (q : Ω) : CkHolderSpaceOn k α Ω ℝ →L[ℝ] ℝ := chartHolderEvalL q
  have hev (u v : CkHolderSpaceOn k α Ω ℝ) (h : ∀ q, ev q u = ev q v) : u = v :=
    CkHolderSpaceOn.ext h
  have hM (q : Ω) (a b : CkHolderSpaceOn k α Ω ℝ) :
      ev q (M a b) = ev q a * ev q b := by simp [ev, M]
  let one : CkHolderSpaceOn k α Ω ℝ :=
    contDiffChartHolder Ω hΩK hKU hK hKconv hU hα (fun _ => 1) contDiffOn_const
  have hone (q : Ω) : ev q one = 1 := contDiffChartHolder_apply Ω hΩK hKU hK hKconv hU hα _ _ q
  let s (q : Vec l) := ‖Y₀ q‖⁻¹
  have hS : ContDiffOn ℝ (k + 1 : ℕ) s U := fun q hq =>
    ((((hY.contDiffAt (hU.mem_nhds hq)).norm ℝ (hNe q hq)).inv
      (norm_ne_zero_iff.mpr (hNe q hq))).contDiffWithinAt)
  let b := contDiffChartHolder Ω hΩK hKU hK hKconv hU hα s hS
  have hb (q : Ω) : ev q b = ‖Y₀ q‖⁻¹ :=
    contDiffChartHolder_apply Ω hΩK hKU hK hKconv hU hα s hS q
  have hr (W : CkHolderSpaceOn k α Ω (Vec d)) (q : Ω) : ev q (r W) = ‖X₀ q + W q‖ ^ 2 := by
    simp only [ev, chartHolderEvalL_apply, r, pinner, holderChartBilinearL_apply, Y,
      CkHolderSpaceOn.coe_add, Pi.add_apply]
    change ⟪X₀ q + W q, X₀ q + W q⟫_ℝ = _
    exact real_inner_self_eq_norm_sq _
  have hprod (q : Ω) : ev q (r W₀) * (ev q b * ev q b) = 1 := by
    rw [hr, hb, ← hY₀ q, ← sq, ← mul_pow, mul_inv_cancel₀
      (norm_ne_zero_iff.mpr (hNe q (hKU (hΩK q.property)))), one_pow]
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hY.continuousOn.mono hKU)
  let c := (max B 0 + 1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hbmin (q : Ω) : c ≤ ev q b := by
    rw [hb]
    apply inv_anti₀ (norm_pos_iff.mpr (hNe q (hKU (hΩK q.property))))
    exact (hB q (hΩK q.property)).trans (by linarith [le_max_left B 0])
  obtain ⟨smap, _, hsmap, hvalues⟩ := exists_analyticAt_pointwiseInvSqrt M one ev hev
    (fun q w => w.norm_apply_le q) hM hone (r W₀) b hc hbmin hprod
  have hAY : AnalyticAt ℝ Y W₀ := analyticAt_const.add analyticAt_id
  have hAr : AnalyticAt ℝ r W₀ := (pinner.analyticAt_bilinear (Y W₀, Y W₀)).comp₂ hAY hAY
  let smulChart := holderChartBilinearL (k := k) (lsmul ℝ ℝ (E := Vec d)) hconv hα
  refine ⟨fun W => smulChart (smap (r W)) (Y W),
    (smulChart.analyticAt_bilinear (smap (r W₀), Y W₀)).comp₂ (hsmap.comp hAr) hAY, ?_⟩
  have hEvent := hAr.continuousAt.tendsto.eventually hvalues
  filter_upwards [hEvent] with W hW
  intro q
  have hs := hW q
  rw [hr] at hs
  simp only [ev, chartHolderEvalL_apply, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hs
  simp [smulChart, Y, CkHolderSpaceOn.coe_add, hs]

end

end Schauder.Analyticity
