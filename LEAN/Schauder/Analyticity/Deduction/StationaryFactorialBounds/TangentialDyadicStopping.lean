import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The stopping scale for the tangential difference quotient iteration -/

namespace Schauder.Analyticity

/-- The radii used to pass from the inner cylinder to the fixed larger one. -/
noncomputable def tangentialDyadicRadius (R d : ℝ) (ℓ : ℕ) : ℝ :=
  R + d * (1 - 1 / (2 : ℝ) ^ ℓ)

@[simp]
theorem tangentialDyadicRadius_zero (R d : ℝ) : tangentialDyadicRadius R d 0 = R := by
  simp [tangentialDyadicRadius]

theorem tangentialDyadicRadius_succ_sub (R d : ℝ) (ℓ : ℕ) :
    tangentialDyadicRadius R d (ℓ + 1) - tangentialDyadicRadius R d ℓ =
      d / (2 : ℝ) ^ (ℓ + 1) := by
  have hPow : (2 : ℝ) ^ ℓ ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [tangentialDyadicRadius, pow_succ]
  field_simp [hPow]
  ring

/-- A nonzero step smaller than `d/32` has a dyadic stopping scale in
`[16|t|, 32|t|)`. Every earlier radius gap is at least that scale, so
the difference quotient estimate can be used with its strict gap. -/
theorem exists_tangentialDyadicStopping (R : ℝ) {d t : ℝ}
    (hd : 0 < d) (ht₀ : 0 < |t|) (ht : |t| < d / 32) :
    ∃ m : ℕ, 1 ≤ m ∧ 16 * |t| ≤ d / (2 : ℝ) ^ m ∧ d / (2 : ℝ) ^ m < 32 * |t| ∧
      ∀ ℓ < m,
        d / (2 : ℝ) ^ m ≤ tangentialDyadicRadius R d (ℓ + 1) - tangentialDyadicRadius R d ℓ ∧
        8 * |t| < tangentialDyadicRadius R d (ℓ + 1) - tangentialDyadicRadius R d ℓ := by
  have hPos : 0 < 32 * |t| := mul_pos (by norm_num) ht₀
  have hStep : 32 * |t| < d := by linarith only [ht]
  have hRatio : 1 ≤ d / (32 * |t|) :=
    (le_div_iff₀ hPos).mpr (by simpa only [one_mul] using hStep.le)
  obtain ⟨k, hkLower, hkUpper⟩ := exists_nat_pow_near hRatio (by norm_num : (1 : ℝ) < 2)
  have hPow : 0 < (2 : ℝ) ^ (k + 1) := pow_pos (by norm_num) _
  have hLower : 16 * |t| ≤ d / (2 : ℝ) ^ (k + 1) := by
    apply (le_div_iff₀ hPow).mpr
    calc
      16 * |t| * (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * (32 * |t|) := by
        rw [pow_succ]
        ring
      _ ≤ d := (le_div_iff₀ hPos).mp hkLower
  have hUpper : d / (2 : ℝ) ^ (k + 1) < 32 * |t| := by
    apply (div_lt_iff₀ hPow).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hPos).mp hkUpper
  refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), hLower, hUpper, ?_⟩
  intro ℓ hℓ
  have hMono : (2 : ℝ) ^ (ℓ + 1) ≤ (2 : ℝ) ^ (k + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hℓ)
  have hGap : d / (2 : ℝ) ^ (k + 1) ≤ d / (2 : ℝ) ^ (ℓ + 1) :=
    div_le_div_of_nonneg_left hd.le (pow_pos (by norm_num) _) hMono
  rw [tangentialDyadicRadius_succ_sub]
  exact ⟨hGap, (show 8 * |t| < 16 * |t| by linarith only [ht₀]).trans_le (hLower.trans hGap)⟩

end Schauder.Analyticity
