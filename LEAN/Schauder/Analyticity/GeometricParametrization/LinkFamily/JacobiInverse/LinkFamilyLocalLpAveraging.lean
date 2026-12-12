import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Local averaging for chart estimates -/

namespace Schauder.Analyticity

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal NNReal

/-- The value of a Lipschitz function at the center of a ball is controlled by its
ambient `L²` norm and the oscillation allowed by the Lipschitz constant. -/
theorem norm_le_mul_norm_toLp_add_of_lipschitzOnWith_ball
    {X F : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    [IsOpenPosMeasure μ] [IsFiniteMeasureOnCompacts μ]
    {Ω : Set X} {x : X} {r : ℝ} (hr : 0 < r) (hΩ : ball x r ⊆ Ω)
    {u : X → F} (hu : MemLp u 2 (μ.restrict Ω)) {K : ℝ≥0}
    (hLip : LipschitzOnWith K u (ball x r)) :
    ‖u x‖ ≤ ((μ (ball x r)).toReal ^ (1 / 2 : ℝ))⁻¹ * ‖hu.toLp u‖ + ↑K * r := by
  let ν := μ.restrict (ball x r)
  let a := max (‖u x‖ - (K : ℝ) * r) 0
  have ha : 0 ≤ a := le_max_right _ _
  have hpoint : ∀ᵐ y ∂ν, ‖(fun _ : X => a) y‖ ≤ ‖u y‖ := by
    filter_upwards [ae_restrict_mem (μ := μ) isOpen_ball.measurableSet] with y hy
    have hdist : dist (u x) (u y) ≤ (K : ℝ) * r := by
      refine (hLip.dist_le_mul x (mem_ball_self hr) y hy).trans ?_
      rw [dist_comm x y]
      exact mul_le_mul_of_nonneg_left (mem_ball.mp hy).le K.coe_nonneg
    have htri := dist_triangle (u x) (u y) (0 : F)
    rw [dist_zero_right, dist_zero_right] at htri
    rw [Real.norm_of_nonneg ha]
    exact max_le (by linarith only [htri, hdist]) (norm_nonneg _)
  have hν : ν ≤ μ.restrict Ω := restrict_mono_set _ hΩ
  have hnorm : eLpNorm (fun _ : X => a) 2 ν ≤ eLpNorm u 2 (μ.restrict Ω) :=
    (eLpNorm_mono_ae aestronglyMeasurable_const hpoint).trans (eLpNorm_mono_measure u hν)
  have hmass : ν univ = μ (ball x r) := restrict_apply_univ _
  have hreal := ENNReal.toReal_mono hu.eLpNorm_ne_top hnorm
  rw [eLpNorm_const' a (by norm_num) (by simp), hmass, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    toReal_eNorm, Real.norm_of_nonneg ha, ← Lp.norm_toLp u hu] at hreal
  have hTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hTwo] at hreal
  have hscale : 0 < (μ (ball x r)).toReal ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos (measure_ball_pos μ x hr).ne' measure_ball_ne_top) _
  have hab := (le_inv_mul_iff₀' hscale).mpr hreal
  exact sub_le_iff_le_add.mp ((le_max_left _ _).trans hab)

end Schauder.Analyticity
