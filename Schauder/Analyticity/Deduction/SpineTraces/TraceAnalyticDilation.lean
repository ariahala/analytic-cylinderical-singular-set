import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-! # Returning analytic spine traces from unit to physical scale -/

namespace Schauder.Analyticity

open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Analyticity of the unit-scale trace transfers to the physical spine ball
under any positive dilation. -/
theorem analyticOnNhd_ball_of_dilated_trace {f : E → F} {ρ R : ℝ} (hρ : 0 < ρ)
    (h : AnalyticOnNhd ℝ (fun y => f (ρ • y)) (ball 0 R)) :
    AnalyticOnNhd ℝ f (ball 0 (ρ * R)) := by
  let L : E →L[ℝ] E := ρ⁻¹ • ContinuousLinearMap.id ℝ E
  have hL (y : E) (hy : y ∈ ball 0 (ρ * R)) : L y ∈ ball 0 R := by
    rw [mem_ball_zero_iff]
    change ‖ρ⁻¹ • y‖ < R
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← div_eq_inv_mul]
    exact (div_lt_iff₀ hρ).mpr (by simpa only [mul_comm R ρ] using mem_ball_zero_iff.mp hy)
  have hc : AnalyticOnNhd ℝ ((fun z => f (ρ • z)) ∘ L) (ball 0 (ρ * R)) :=
    fun y hy => (h (L y) (hL y hy)).comp (L.analyticAt y)
  refine hc.congr isOpen_ball fun y _ => ?_
  change f (ρ • (ρ⁻¹ • y)) = f y
  rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]

/-- The unit-scale center also has its value divided by the dilation. This
rescaling gives analyticity of the original Simon graph on the same physical
ball as the other three traces. -/
theorem analyticOnNhd_ball_of_dilated_center_trace {f : E → F} {ρ R : ℝ} (hρ : 0 < ρ)
    (h : AnalyticOnNhd ℝ (fun y => ρ⁻¹ • f (ρ • y)) (ball 0 R)) :
    AnalyticOnNhd ℝ f (ball 0 (ρ * R)) := by
  apply analyticOnNhd_ball_of_dilated_trace hρ
  intro y hy
  have h₁ : AnalyticAt ℝ (fun z => ρ • (ρ⁻¹ • f (ρ • z))) y := analyticAt_const.smul (h y hy)
  simpa only [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul] using h₁

end Schauder.Analyticity
