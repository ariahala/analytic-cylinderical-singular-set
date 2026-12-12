import Schauder.Estimates.Exceptional.ExceptionalBlowupSelection

/-! Removing the radial regularization after the maximum has been bounded. -/

namespace Schauder

open Filter Set
open scoped Topology

/-- A uniform bound on the regularized maximum implies the desired radial
decay on the smaller cylinder. -/
theorem exceptional_decay_of_regularized_bound {n : ℕ} {q : Point n → ℝ}
    {α M : ℝ} (hα : 0 ≤ α)
    (hbound : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ p ∈ cylinder n 1,
      exceptionalRegularizedWeight α ε p * ‖q p‖ ≤ M) :
    ∀ p ∈ cylinder n (7 / 8),
      ‖q p‖ ≤ ((1 / 8 : ℝ) ^ (1 + α))⁻¹ * M * p.1 ^ α := by
  intro p hp
  have hp1 : p ∈ cylinder n 1 := by
    refine ⟨⟨hp.1.1, hp.1.2.trans (by norm_num)⟩, ?_⟩
    exact Metric.ball_subset_ball (by norm_num) hp.2
  have hd : (1 / 8 : ℝ) ≤ exceptionalBoundaryDistance p := by
    apply le_min
    · linarith only [hp.1.2]
    · have h := Metric.mem_ball.mp hp.2
      rw [dist_zero_right] at h
      linarith only [h]
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  have hlim : Tendsto (fun ε : ℝ => M * (p.1 + ε) ^ α) (𝓝[>] 0) (𝓝 (M * p.1 ^ α)) := by
    have hc : ContinuousAt (fun ε : ℝ => M * (p.1 + ε) ^ α) 0 :=
      continuousAt_const.mul (((Real.continuous_rpow_const hα).comp (continuous_const.add continuous_id)).continuousAt)
    simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_bound : exceptionalBoundaryDistance p ^ (1 + α) * ‖q p‖ ≤ M * p.1 ^ α := by
    apply ge_of_tendsto hlim
    filter_upwards [hε] with ε hε'
    have h := hbound ε hε' p hp1
    change (exceptionalBoundaryDistance p ^ (1 + α) / (p.1 + ε) ^ α) * ‖q p‖ ≤ M at h
    rw [div_mul_eq_mul_div] at h
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (add_pos hp.1.1 hε'.1) _)).mp h
  have hpow := Real.rpow_le_rpow (by norm_num : 0 ≤ (1 / 8 : ℝ)) hd (by positivity : 0 ≤ 1 + α)
  have hp' : (0 : ℝ) < (1 / 8 : ℝ) ^ (1 + α) := Real.rpow_pos_of_pos (by norm_num) _
  rw [mul_assoc, ← div_eq_inv_mul]
  exact (le_div_iff₀ hp').mpr (by
    rw [mul_comm ‖q p‖]
    exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hlim_bound)

end Schauder
