import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.ChartSobolevTaylorEvaluation
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonSobolevTaylorSeriesWeights
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Realization of analytic chart functions on angular Sobolev coordinates -/

namespace Schauder.Analyticity

open BesselPotentialSpace Metric Module Set
open scoped BesselPotentialSpace ENNReal NNReal

noncomputable section

variable {E P ι : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] {s : ℝ}

/-- Reconstruct the real jet represented by the finite family of Sobolev
coordinate fields at a chart point. -/
def chartBesselRealJet (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) (e : ι → P)
    (u : ι → H^{s}(E)) (x : E) : P :=
  ∑ i, (chartBesselPointEvalL hs h₀ x (u i)).re • e i

private theorem eval_chartSobolevTaylorTerm
    (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) (e : ι → P)
    (p : FormalMultilinearSeries ℝ P H^{s}(E)) (u : ι → H^{s}(E)) (x : E)
    (hreal : ∀ i, (((chartBesselPointEvalL hs h₀ x (u i)).re : ℝ) : ℂ) =
      chartBesselPointEvalL hs h₀ x (u i)) (n : ℕ) :
    chartBesselPointEvalL hs h₀ x
      (basisProductPowerSeries (mulCLM hs) (fun n w => p n (fun j => e (w j))) n (fun _ => u)) =
      chartBesselPointEvalL hs h₀ x (p n (fun _ => chartBesselRealJet hs h₀ e u x)) := by
  let ev := chartBesselPointEvalL hs h₀ x
  let evR := ev.restrictScalars ℝ
  rw [eval_basisProductPowerSeries _ _ ev (chartBesselPointEvalL_mulCLM hs h₀ x)]
  change _ = evR (p n (fun _ => ∑ i, (ev (u i)).re • e i))
  rw [multilinear_diag_sum_eq_coordinate_sum, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_smul, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_prod]
  have hProd : (∏ j, ((ev (u (w j))).re : ℂ)) = ∏ j, ev (u (w j)) :=
    Finset.prod_congr rfl fun j _ => hreal (w j)
  exact congrArg (fun q : ℂ => q * ev (p n (fun j => e (w j)))) hProd.symm

/-- A real analytic Sobolev-valued chart function has an analytic lift to
Sobolev coordinate fields. Evaluating it on real coordinate fields agrees
pointwise with evaluating the original function at the reconstructed jet.
If the original function vanishes to first order, its lift also does. -/
theorem exists_analytic_chartSobolevSuperposition (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (e : ι → P) {F : P → H^{s}(E)} (hF : AnalyticAt ℝ F 0) :
    ∃ (δ : ℝ) (G : (ι → H^{s}(E)) → H^{s}(E)), 0 < δ ∧
      AnalyticOnNhd ℝ G (ball 0 δ) ∧
      (F 0 = 0 → fderiv ℝ F 0 = 0 → G 0 = 0 ∧ fderiv ℝ G 0 = 0) ∧
      ∀ u ∈ ball (0 : ι → H^{s}(E)) δ, ∀ x : E,
        (∀ i, (((chartBesselPointEvalL hs h₀ x (u i)).re : ℝ) : ℂ) =
          chartBesselPointEvalL hs h₀ x (u i)) →
        chartBesselPointEvalL hs h₀ x (G u) =
          chartBesselPointEvalL hs h₀ x (F (chartBesselRealJet hs h₀ e u x)) := by
  obtain ⟨p,R,hp⟩ := hF
  obtain ⟨q,hq,hqR⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hp.r_pos
  have hqr : (q : ℝ≥0∞) < R := by simpa only [zero_add] using hqR
  have hq' : 0 < (q : ℝ) := hq
  obtain ⟨C,L,hC,hL,hcoeff⟩ := exists_norm_coordinateTaylorCoeff_le p e hq (hqr.trans_le hp.r_le)
  obtain ⟨K,hK,hJet⟩ := exists_norm_chartBesselJet_le hs h₀ e
  let B := mulCLM hs
  let c (n : ℕ) (w : Fin n → ι) := p n (fun j => e (w j))
  let A : ℝ := (Fintype.card ι : ℝ) * ‖B‖ * L
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let M := 1 + K + A
  have hM : 0 < M := by dsimp [M]; linarith
  let δ : ℝ≥0 := ⟨min 1 (q : ℝ) / (2 * M), by positivity⟩
  have hδ' : 0 < (δ : ℝ) := div_pos (lt_min zero_lt_one hq') (by positivity)
  have hδ : 0 < δ := hδ'
  have hMδ : M * (δ : ℝ) = min 1 (q : ℝ) / 2 := by
    change M * (min 1 (q : ℝ) / (2 * M)) = _
    field_simp [hM.ne']
  have hgeom : A * (δ : ℝ) < 1 := by
    have h := mul_le_mul_of_nonneg_right (show A ≤ M by dsimp [M]; linarith) hδ'.le
    linarith only [h, hMδ, min_le_left (1 : ℝ) (q : ℝ)]
  have hsmall : K * (δ : ℝ) < (q : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show K ≤ M by dsimp [M]; linarith) hδ'.le
    linarith only [h, hMδ, min_le_right (1 : ℝ) (q : ℝ), hq']
  let G := (basisProductPowerSeries B c).sum
  have hG := hasFPowerSeriesOnBall_basisProductPowerSeries B c hC.le hL.le hcoeff hδ hgeom
  refine ⟨δ,G,hδ',?_,?_,?_⟩
  · intro u hu
    rw [← Metric.eball_coe] at hu
    exact ((hG.analyticOnNhd u hu).restrictScalars : AnalyticAt ℝ G u)
  · intro hF₀ hF₁
    have hc₀ (w : Fin 0 → ι) : c 0 w = 0 := (hp.coeff_zero _).trans hF₀
    have hc₁ (w : Fin 1 → ι) : c 1 w = 0 := by
      have h := congrArg (fun L : P →L[ℝ] H^{s}(E) => L (e (w 0))) hp.hasFPowerSeriesAt.fderiv_eq
      rw [hF₁, zero_apply, continuousMultilinearCurryFin1_apply] at h
      have heq : Fin.snoc (0 : Fin 0 → P) (e (w 0)) = fun j : Fin 1 => e (w j) := by
        funext j
        have hj : j = Fin.last 0 := (Fin.eq_zero j).trans (Fin.eq_zero (Fin.last 0)).symm
        rw [hj, Fin.snoc_last]
        rfl
      rw [heq] at h
      exact h.symm
    obtain ⟨hG₀,hG₁⟩ := basisProductPowerSeries_sum_zero_and_fderiv_zero B c hG hc₀ hc₁
    refine ⟨hG₀,?_⟩
    have hd := hG.hasFPowerSeriesAt.differentiableAt.fderiv_restrictScalars (𝕜 := ℝ)
    rw [hd, hG₁]
    rfl
  · intro u hu x hreal
    let z := chartBesselRealJet hs h₀ e u x
    have huz : ‖z‖ < (q : ℝ) :=
      ((hJet u x).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le hK)).trans_lt hsmall
    have hz : z ∈ eball (0 : P) R := by
      apply eball_subset_eball hqr.le
      rw [Metric.eball_coe]
      exact mem_ball_zero_iff.mpr huz
    rw [← Metric.eball_coe] at hu
    let ev := chartBesselPointEvalL hs h₀ x
    have hsumG : HasSum (fun n => ev (p n (fun _ => z))) (ev (G u)) := by
      simpa only [zero_add, Function.comp_apply, ev, B, c, z,
        eval_chartSobolevTaylorTerm hs h₀ e p u x hreal] using ev.hasSum (hG.hasSum hu)
    have hsumF : HasSum (fun n => ev (p n (fun _ => z))) (ev (F z)) := by
      simpa only [zero_add, Function.comp_apply] using ev.hasSum (hp.hasSum hz)
    exact hsumG.unique hsumF

end

end Schauder.Analyticity
