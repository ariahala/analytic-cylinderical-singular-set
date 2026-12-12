import Schauder.Analyticity.Foundations.SharedAnalysis.AnalyticLocalDerivativeBounds
import Schauder.Analyticity.Foundations.SharedAnalysis.ChartBesselPointwiseEvaluation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonAreaCovectorTaylor

/-! # The angular Sobolev remainder after subtracting the model area covector -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ENNReal Topology

variable {E P : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P] {s : ℝ}

/-- The area covector after subtracting its constant and linear model terms. -/
noncomputable def chartSobolevCovectorRemainder (J : P → P →L[ℝ] H^{s}(E)) (j : P) : P →L[ℝ] H^{s}(E) :=
  J j - J 0 - fderiv ℝ J 0 j

/-- The Sobolev remainder vanishes to first order, has a common factorial bound, and
has a two-point Lipschitz bound proportional to the larger independent jet. -/
theorem exists_analytic_chartSobolevCovectorRemainder
    {r : ℝ} (hr : 0 < r) {J : P → P →L[ℝ] H^{s}(E)} (hJ : AnalyticOnNhd ℝ J (ball 0 r)) :
    let R := chartSobolevCovectorRemainder J
    ∃ t C L K : ℝ, 0 < t ∧ 0 < C ∧ 0 < L ∧ 0 ≤ K ∧ ball (0 : P) t ⊆ ball 0 r ∧
      R 0 = 0 ∧ fderiv ℝ R 0 = 0 ∧ AnalyticOnNhd ℝ R (ball 0 t) ∧
      (∀ j ∈ ball 0 t, ∀ n : ℕ, ‖iteratedFDeriv ℝ n R j‖ ≤ (n.factorial : ℝ) * (C * L ^ n)) ∧
      ∀ a ∈ ball 0 t, ∀ b ∈ ball 0 t, ‖R a - R b‖ ≤ K * max ‖a‖ ‖b‖ * ‖a - b‖ := by
  intro R
  have hJ₀ := hJ 0 (mem_ball_self hr)
  have hR : AnalyticOnNhd ℝ R (ball 0 r) := fun j hj =>
    ((hJ j hj).sub analyticAt_const).sub ((fderiv ℝ J 0).analyticAt j)
  have hR₀ : R 0 = 0 := by simp only [R, chartSobolevCovectorRemainder, sub_self, map_zero]
  have hR' : fderiv ℝ R 0 = 0 := by
    have h := (hJ₀.differentiableAt.hasFDerivAt.sub (hasFDerivAt_const (J 0) (0 : P))).sub
      (fderiv ℝ J 0).hasFDerivAt
    change fderiv ℝ ((J - fun _ => J 0) - ⇑(fderiv ℝ J 0)) 0 = 0
    simpa only [sub_zero, sub_self] using h.fderiv
  obtain ⟨u,C,L,hu,hC,hL,hDiff⟩ := exists_norm_iteratedFDeriv_le_factorial_of_analyticAt (hR 0 (mem_ball_self hr))
  obtain ⟨K,hK,w,hw,hTaylor⟩ := exists_ball_taylorRemainder_increment_bound J (analyticAt_simonTaylorIncrement hJ₀)
  let t := min r (min u w)
  have htr : ball (0 : P) t ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have htu : ball (0 : P) t ⊆ ball 0 u := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have htw : ball (0 : P) t ⊆ ball 0 w := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨t,C,L,K,lt_min hr (lt_min hu hw),hC,hL,hK,htr,hR₀,hR',hR.mono htr,
    fun j hj => hDiff j (htu hj),?_⟩
  intro a ha b hb
  exact hTaylor a b (by simpa only [mem_ball, dist_zero_right] using htw ha)
    (by simpa only [mem_ball, dist_zero_right] using htw hb)

/-- Evaluation of the Sobolev covector on the chart commutes with the subtraction
of the model covector and its linearization in the parameters. -/
theorem chartSobolevCovectorRemainder_pointwise (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    {r : ℝ} (hr : 0 < r) {J : P → P →L[ℝ] H^{s}(E)} (hJ : AnalyticOnNhd ℝ J (ball 0 r))
    (x : E) (jLocal : P → P →L[ℝ] ℝ)
    (hLocal : ∀ j ∈ ball 0 r, ∀ v : P,
      (chartBesselPointEvalL hs h₀ x (J j v)).re = jLocal j v)
    {j : P} (hj : j ∈ ball 0 r) (v : P) :
    (chartBesselPointEvalL hs h₀ x (chartSobolevCovectorRemainder J j v)).re =
      (jLocal j - jLocal 0 - fderiv ℝ jLocal 0 j) v := by
  let eval := Complex.reCLM.comp ((chartBesselPointEvalL hs h₀ x).restrictScalars ℝ)
  let L := ContinuousLinearMap.compL ℝ P (H^{s}(E)) ℝ eval
  have hL (a : P) (ha : a ∈ ball 0 r) : L (J a) = jLocal a := by
    ext w
    exact hLocal a ha w
  have hEq : jLocal =ᶠ[𝓝 0] L ∘ J := by
    filter_upwards [ball_mem_nhds 0 hr] with a ha
    exact (hL a ha).symm
  have hD : fderiv ℝ jLocal 0 = L.comp (fderiv ℝ J 0) :=
    ((L.hasFDerivAt.comp 0 (hJ 0 (mem_ball_self hr)).differentiableAt.hasFDerivAt).congr_of_eventuallyEq hEq).fderiv
  change (L (chartSobolevCovectorRemainder J j)) v = _
  rw [chartSobolevCovectorRemainder, map_sub, map_sub, hL j hj, hL 0 (mem_ball_self hr), hD]
  rfl

end Schauder.Analyticity
