import Schauder.Geometry.Link.Charts.LinkCompactInverseMetricEllipticity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth localization that preserves inverse-metric ellipticity. -/

namespace Schauder

open Set Metric
open scoped ContDiff Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Compress the ambient parameter space smoothly into a precompact chart
ball, keeping the original parameters on a smaller closed ball. Composing
the differential coefficients with this map makes them constant outside
the large ball and retains a uniform lower bound for the inverse metric. -/
theorem LinkAtlas.exists_smooth_elliptic_chart_compression (A : LinkAtlas l Γ)
    (i : Fin A.count) {x : Vec l} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsource : closedBall x R ⊆ (A.param i).source) :
    ∃ (ρ : Vec l → Vec l) (c : ℝ), ContDiff ℝ ∞ ρ ∧ 0 < c ∧
      Set.MapsTo ρ univ (closedBall x R) ∧
      Set.EqOn ρ id (closedBall x r) ∧
      (∀ y ∉ ball x R, ρ y = x) ∧
      ∀ y ξ : Vec l, c * ‖ξ‖ ^ 2 ≤
        ∑ a : Fin l, ∑ b : Fin l, ξ a * (linkChartMetric (A.param i) (ρ y))⁻¹ a b * ξ b := by
  let θ : ContDiffBump x := ⟨r, R, hr, hrR⟩
  let ρ (y : Vec l) := x + θ y • (y - x)
  have hρ : ContDiff ℝ ∞ ρ :=
    contDiff_const.add (θ.contDiff.smul (contDiff_id.sub contDiff_const))
  have hzero (y : Vec l) (hy : y ∉ ball x R) : ρ y = x := by
    have hd : R ≤ dist y x := le_of_not_gt (fun h => hy (mem_ball.mpr h))
    simp only [ρ, θ.zero_of_le_dist hd, zero_smul, add_zero]
  have hρR (y : Vec l) : ρ y ∈ closedBall x R := by
    by_cases hy : y ∈ ball x R
    · apply mem_closedBall.mpr
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg θ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) θ.le_one).trans (mem_ball_iff_norm.mp hy).le
    · rw [hzero y hy]
      exact mem_closedBall_self (hr.trans hrR).le
  obtain ⟨c, hc, hmetric⟩ :=
    A.exists_pos_le_inverse_chartMetric_on_compact i (isCompact_closedBall x R) hsource
  refine ⟨ρ, c, hρ, hc, fun y _ => hρR y, ?_, hzero, fun y ξ => hmetric (ρ y) (hρR y) ξ⟩
  intro y hy
  change x + θ y • (y - x) = y
  rw [θ.one_of_mem_closedBall hy, one_smul]
  abel

end Schauder
