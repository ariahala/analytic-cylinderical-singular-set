import Schauder.Analyticity.Foundations.SharedAnalysis.AnalyticPowerSeriesDerivativeBound

/-! # A common factorial estimate on a neighborhood of an analytic map -/

namespace Schauder.Analyticity

open Metric
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Analyticity at one point gives geometric bounds on all Taylor
coefficients there and a uniform factorial estimate on a smaller ball. -/
theorem exists_norm_iteratedFDeriv_le_factorial_of_analyticAt
    {f : E → F} {x : E} (hf : AnalyticAt ℝ f x) :
    ∃ r C L : ℝ, 0 < r ∧ 0 < C ∧ 0 < L ∧
      ∀ y ∈ ball x r, ∀ n : ℕ, ‖iteratedFDeriv ℝ n f y‖ ≤ (n.factorial : ℝ) * (C * L ^ n) := by
  obtain ⟨p,R,h⟩ := hf
  obtain ⟨q,hq,hqR⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp h.r_pos
  have hqr : (q : ℝ≥0∞) < R := by simpa only [zero_add] using hqR
  obtain ⟨C,hC,hp⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hq (hqr.trans_le h.r_le)
  have hq' : 0 < (q : ℝ) := hq
  let L : ℝ := (q : ℝ)⁻¹
  have hL : 0 < L := inv_pos.mpr hq'
  have hcoeff (n : ℕ) : ‖p n‖ ≤ C * L ^ n := by
    simpa only [L, inv_pow, div_eq_mul_inv] using hp n
  refine ⟨(q : ℝ)/4, 2*C, 2*L, by positivity, by positivity, by positivity, ?_⟩
  intro y hy n
  let z := y - x
  have hz : ‖z‖ < (q : ℝ)/4 := by simpa only [z, mem_ball, dist_eq_norm] using hy
  have hzr : (‖z‖₊ : ℝ≥0∞) < R := by
    apply lt_trans _ hqr
    apply ENNReal.coe_lt_coe.mpr
    change ‖z‖ < (q : ℝ)
    exact hz.trans (by linarith only [hq'])
  have hnear : L * ‖z‖ ≤ 1/4 := by
    calc
      _ ≤ L * ((q : ℝ)/4) := mul_le_mul_of_nonneg_left hz.le hL.le
      _ = _ := by dsimp only [L]; field_simp [hq'.ne']
  have hBound := norm_iteratedFDeriv_le_on_smaller_powerSeries_ball h hzr hC.le hL hcoeff hnear n
  have hpoint : x + z = y := by dsimp only [z]; rw [add_comm, sub_add_cancel]
  simpa only [hpoint] using hBound

end Schauder.Analyticity
