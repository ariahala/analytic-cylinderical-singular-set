import Schauder.Estimates.Superlinear.Spine.SuperlinearTentCalculus
import Schauder.Estimates.Superlinear.Interior.SuperlinearInteriorLocalization

/-! The coefficient bounds on a fixed rescaled ball, uniformly in the center radius. -/

namespace Schauder

open Metric
open scoped NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The rescaled angular and drift coefficients satisfy the interior estimate
on the ball of radius 1/8. The constants do not involve the center radius. -/
theorem superlinear_spine_coefficient_bounds {e : V} (he : ‖e‖ = 1)
    (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) :
    let S := ball (0 : V) (1 / 8)
    let R := fun x => 1 + superlinearRadius e x
    let a := fun x => (R x ^ 2)⁻¹
    let b := fun x => ((k : ℝ) + 1) / R x
    (∀ x ∈ S, (1 / 2 : ℝ) ≤ a x) ∧
      LipschitzOnWith 8 a S ∧ HolderBoundOn α S a 8 ∧ HolderBoundOn α S b (2 * (k + 1)) := by
  intro S R a b
  have hR (x : V) (hx : x ∈ S) : 7 / 8 ≤ R x ∧ R x ≤ 9 / 8 := by
    have hn : ‖x‖ < (1 / 8 : ℝ) := by
      simpa only [S, mem_ball, dist_zero_right] using hx
    have habs := abs_real_inner_le_norm e x
    rw [he, one_mul] at habs
    change |superlinearRadius e x| ≤ ‖x‖ at habs
    have h := abs_le.mp (habs.trans hn.le)
    change 7 / 8 ≤ 1 + superlinearRadius e x ∧ 1 + superlinearRadius e x ≤ 9 / 8
    constructor <;> linarith only [h.1, h.2]
  have hr (x : V) (hx : x ∈ S) : 0 < R x := (by norm_num : (0 : ℝ) < 7 / 8).trans_le (hR x hx).1
  have hRdiff (x y : V) : |R x - R y| ≤ dist x y := by
    change |1 + ⟪e, x⟫_ℝ - (1 + ⟪e, y⟫_ℝ)| ≤ dist x y
    rw [add_sub_add_left_eq_sub, ← inner_sub_right, dist_eq_norm]
    simpa only [he, one_mul] using abs_real_inner_le_norm e (x - y)
  have hinv (x : V) (hx : x ∈ S) : 0 ≤ (R x)⁻¹ ∧ (R x)⁻¹ ≤ 2 :=
    ⟨inv_nonneg.mpr (hr x hx).le, (inv_le_comm₀ (hr x hx) (by norm_num)).mpr
      ((by norm_num : (2 : ℝ)⁻¹ ≤ 7 / 8).trans (hR x hx).1)⟩
  have hinv_diff (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
      |(R x)⁻¹ - (R y)⁻¹| ≤ 2 * dist x y := by
    have heq : (R x)⁻¹ - (R y)⁻¹ = (R y - R x) / (R x * R y) := by
      field_simp [(hr x hx).ne', (hr y hy).ne']
    have hp : 0 < R x * R y := mul_pos (hr x hx) (hr y hy)
    rw [heq, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    calc
      _ ≤ dist x y := by rw [abs_sub_comm]; exact hRdiff x y
      _ ≤ 2 * dist x y * (R x * R y) := by
        have hprod := mul_le_mul (hR x hx).1 (hR y hy).1 (by norm_num) (hr x hx).le
        have htwo : 1 ≤ 2 * (R x * R y) := by linarith only [hprod]
        nlinarith only [mul_le_mul_of_nonneg_right htwo (dist_nonneg (x := x) (y := y))]
  have hA_norm (x : V) (hx : x ∈ S) : ‖a x‖ ≤ 8 := by
    change ‖(R x ^ 2)⁻¹‖ ≤ 8
    rw [← inv_pow, Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (hinv x hx).1 (hinv x hx).2 2).trans (by norm_num)
  have hA_diff (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
      dist (a x) (a y) ≤ 8 * dist x y := by
    rw [Real.dist_eq]
    change |(R x ^ 2)⁻¹ - (R y ^ 2)⁻¹| ≤ _
    rw [← inv_pow, ← inv_pow, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hinv x hx).1 (hinv y hy).1)]
    calc
      _ ≤ (2 + 2) * (2 * dist x y) := mul_le_mul
        (add_le_add (hinv x hx).2 (hinv y hy).2) (hinv_diff x hx y hy) (by positivity) (by positivity)
      _ = _ := by ring
  have hD (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) : dist x y ≤ dist x y ^ (α : ℝ) := by
    have hx' : dist x 0 < (1 / 8 : ℝ) := hx
    have hy' : dist y 0 < (1 / 8 : ℝ) := hy
    have hxy : dist x y ≤ 1 := by
      have h := dist_triangle_right x y (0 : V)
      linarith only [h, hx', hy']
    calc
      dist x y = (dist x y) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hxy α.coe_nonneg (by exact_mod_cast hα)
  refine ⟨?_, LipschitzOnWith.of_dist_le_mul (fun x hx y hy => hA_diff x hx y hy),
    ⟨hA_norm, HolderOnWith.of_dist_le ?_⟩, ⟨?_, HolderOnWith.of_dist_le ?_⟩⟩
  · intro x hx
    change (1 / 2 : ℝ) ≤ (R x ^ 2)⁻¹
    have hs := pow_le_pow_left₀ (hr x hx).le (hR x hx).2 2
    apply (le_inv_comm₀ (by norm_num) (pow_pos (hr x hx) 2)).mpr
    nlinarith only [hs]
  · intro x hx y hy
    exact (hA_diff x hx y hy).trans (mul_le_mul_of_nonneg_left (hD x hx y hy) (by norm_num))
  · intro x hx
    change ‖((k : ℝ) + 1) / R x‖ ≤ (↑(2 * (k + 1) : ℝ≥0) : ℝ)
    have hk : 0 ≤ (k : ℝ) + 1 := by positivity
    rw [div_eq_mul_inv, Real.norm_of_nonneg (mul_nonneg hk (hinv x hx).1)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (hinv x hx).2 (by positivity : (0 : ℝ) ≤ k + 1)]
  · intro x hx y hy
    rw [Real.dist_eq]
    change |((k : ℝ) + 1) / R x - ((k : ℝ) + 1) / R y| ≤ _
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    push_cast
    calc
      _ ≤ ((k : ℝ) + 1) * (2 * dist x y) := mul_le_mul_of_nonneg_left (hinv_diff x hx y hy) (by positivity)
      _ = (2 * ((k : ℝ) + 1)) * dist x y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hD x hx y hy) (by positivity)

end

end Schauder
