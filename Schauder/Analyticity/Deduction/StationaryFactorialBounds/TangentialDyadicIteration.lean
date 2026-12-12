import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-order dyadic iteration for tangential localization

The scalar argument removes the terminal reciprocal difference-quotient
factor once a localized estimate is available on consecutive dyadic radii.
-/

namespace Schauder.Analyticity

/-- A factor at most `1/4` absorbs the growth of the localization loss
along a finite dyadic chain. After division by `2 ^ i`, the same barrier
holds at index `i` whenever it holds at index `i + 1`. -/
theorem le_of_dyadic_recurrence {F : ℕ → ℝ} {m : ℕ} {a q : ℝ}
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hq' : q ≤ 1 / 4)
    (hterminal : F m ≤ (2 : ℝ) ^ m * (32 * a))
    (hstep : ∀ i < m, F i ≤ q * F (i + 1) + (2 : ℝ) ^ i * (2 * a)) :
    F 0 ≤ 32 * a := by
  suffices h : F 0 ≤ (2 : ℝ) ^ (0 : ℕ) * (32 * a) by simpa using h
  refine Nat.decreasingInduction (motive := fun i _ => F i ≤ (2 : ℝ) ^ i * (32 * a))
    (fun i hi ih => ?_) hterminal (Nat.zero_le m)
  have hpow (j : ℕ) : 0 ≤ (2 : ℝ) ^ j := pow_nonneg (by norm_num) _
  have hbarrier : 0 ≤ (2 : ℝ) ^ (i + 1) * (32 * a) :=
    mul_nonneg (hpow _) (mul_nonneg (by norm_num) ha)
  calc
    F i ≤ q * F (i + 1) + (2 : ℝ) ^ i * (2 * a) := hstep i hi
    _ ≤ q * ((2 : ℝ) ^ (i + 1) * (32 * a)) + (2 : ℝ) ^ i * (2 * a) :=
      add_le_add (mul_le_mul_of_nonneg_left ih hq) le_rfl
    _ ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ (i + 1) * (32 * a)) + (2 : ℝ) ^ i * (2 * a) :=
      add_le_add (mul_le_mul_of_nonneg_right hq' hbarrier) le_rfl
    _ = (2 : ℝ) ^ i * (18 * a) := by rw [pow_succ]; ring
    _ ≤ (2 : ℝ) ^ i * (32 * a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num) ha) (hpow _)

/-- The terminal reciprocal step size is harmless at a dyadic scale less
than `32 * t`. The bound on the inner radius is independent of `t`. -/
theorem finiteDifference_le_of_dyadic_recurrence {F : ℕ → ℝ} {m : ℕ} {A d t q : ℝ}
    (hA : 0 ≤ A) (hd : 0 < d) (ht : 0 < t) (hq : 0 ≤ q) (hq' : q ≤ 1 / 4)
    (hstop : d / (2 : ℝ) ^ m < 32 * t) (hterminal : F m ≤ A / t)
    (hstep : ∀ i < m, F i ≤ q * F (i + 1) + A / (d / (2 : ℝ) ^ (i + 1))) :
    F 0 ≤ 32 * (A / d) := by
  have hscale : 1 / t ≤ (32 * (2 : ℝ) ^ m) / d := by
    apply (div_le_div_iff₀ ht hd).mpr
    have hmul := (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) m)).mp hstop
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul.le
  apply le_of_dyadic_recurrence (div_nonneg hA hd.le) hq hq'
  · calc
      F m ≤ A / t := hterminal
      _ = A * (1 / t) := by ring
      _ ≤ A * ((32 * (2 : ℝ) ^ m) / d) := mul_le_mul_of_nonneg_left hscale hA
      _ = (2 : ℝ) ^ m * (32 * (A / d)) := by ring
  · intro i hi
    calc
      F i ≤ q * F (i + 1) + A / (d / (2 : ℝ) ^ (i + 1)) := hstep i hi
      _ = q * F (i + 1) + (2 : ℝ) ^ i * (2 * (A / d)) := by
        rw [div_div_eq_mul_div, pow_succ]
        ring

end Schauder.Analyticity
