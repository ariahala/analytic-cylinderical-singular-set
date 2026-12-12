import Schauder.Estimates.Superlinear.Spine.SuperlinearTentCalculus
import Mathlib.Topology.MetricSpace.Holder

/-! Variation of the radial weight on the fixed ball used near the spine. -/

namespace Schauder

open Metric
open scoped NNReal

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem abs_one_sub_one_add_pow_le {r t : ℝ} (h : |r| ≤ t)
    (ht : t ≤ 1) {j : ℕ} (hj : j ≤ 2) : |1 - (1 + r) ^ j| ≤ 4 * t := by
  have ht₀ : 0 ≤ t := (abs_nonneg r).trans h
  interval_cases j
  · simp only [pow_zero, sub_self, abs_zero]
    positivity
  · rw [pow_one, show 1 - (1 + r) = -r by ring, abs_neg]
    exact h.trans (by linarith only [ht₀])
  · rw [show 1 - (1 + r) ^ 2 = -(r * (2 + r)) by ring, abs_neg, abs_mul]
    have hsum : |(2 : ℝ) + r| ≤ 4 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      linarith only [h, ht]
    exact (mul_le_mul h hsum (abs_nonneg _) ht₀).trans_eq (mul_comm _ _)

/-- The rescaled Hölder bound controls the difference from the center after
multiplication by the corresponding radial weight of order at most two. -/
theorem norm_sub_superlinearSpine_rescale_pow_smul_le {e : V} (he : ‖e‖ = 1)
    {α B : ℝ≥0} (hα : α ≤ 1) {F : ball (0 : V) (1 / 16) → E}
    (hF : ∀ x, ‖F x‖ ≤ (B : ℝ)) (hHolder : HolderWith B α F)
    {j : ℕ} (hj : j ≤ 2) (x : ball (0 : V) (1 / 16)) :
    ‖F ⟨0, mem_ball_self (by norm_num)⟩ -
        (1 + superlinearRadius e (x : V)) ^ j • F x‖ ≤
      5 * (B : ℝ) * ‖(x : V)‖ ^ (α : ℝ) := by
  let c : ball (0 : V) (1 / 16) := ⟨0, mem_ball_self (by norm_num)⟩
  let t := ‖(x : V)‖
  let r := superlinearRadius e (x : V)
  have ht : t ≤ 1 := (mem_ball_zero_iff.mp x.property).le.trans (by norm_num)
  have hr : |r| ≤ t := by
    simpa only [r, t, superlinearRadius, he, one_mul] using abs_real_inner_le_norm e (x : V)
  have htα : t ≤ t ^ (α : ℝ) :=
    (Real.rpow_one t).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) ht α.coe_nonneg (by exact_mod_cast hα))
  have hdiff := hHolder.dist_le c x
  rw [dist_eq_norm] at hdiff
  change ‖F c - F x‖ ≤ (B : ℝ) * dist (0 : V) (x : V) ^ (α : ℝ) at hdiff
  rw [dist_zero_left] at hdiff
  have hw : |1 - (1 + r) ^ j| ≤ 4 * t := abs_one_sub_one_add_pow_le hr ht hj
  change ‖F c - (1 + r) ^ j • F x‖ ≤ 5 * (B : ℝ) * t ^ (α : ℝ)
  rw [show F c - (1 + r) ^ j • F x =
      (F c - F x) + (1 - (1 + r) ^ j) • F x by rw [sub_smul, one_smul]; abel]
  calc
    _ ≤ ‖F c - F x‖ + ‖(1 - (1 + r) ^ j) • F x‖ := norm_add_le _ _
    _ ≤ (B : ℝ) * t ^ (α : ℝ) + (4 * t) * B := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hdiff (mul_le_mul hw (hF x) (norm_nonneg _) (by positivity))
    _ ≤ (B : ℝ) * t ^ (α : ℝ) + (4 * t ^ (α : ℝ)) * B :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htα (by norm_num)) B.coe_nonneg)
    _ = _ := by ring

end Schauder
