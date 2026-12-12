import Schauder.Analyticity.Deduction.StationaryFactorialBounds.TangentialDyadicIteration
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.TangentialDyadicStopping

/-! # The uniform scalar bound at the inner radius -/

namespace Schauder.Analyticity

/-- Every dyadic radius remains in the fixed half-open interval of
admissible radii. -/
theorem tangentialDyadicRadius_mem_Ico (R : ℝ) {d : ℝ} (hd : 0 < d) (i : ℕ) :
    tangentialDyadicRadius R d i ∈ Set.Ico R (R + d) := by
  have hPow₀ : 0 < (2 : ℝ) ^ i := pow_pos (by norm_num) _
  have hPow₁ : 1 ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  have hInv₀ : 0 < 1 / (2 : ℝ) ^ i := one_div_pos.mpr hPow₀
  have hInv₁ : 1 / (2 : ℝ) ^ i ≤ 1 :=
    (div_le_iff₀ hPow₀).mpr (by simpa only [one_mul] using hPow₁)
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hd.le (sub_nonneg.mpr hInv₁))
  · change R + d * (1 - 1 / (2 : ℝ) ^ i) < R + d
    calc
      _ < R + d * 1 := add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left (sub_lt_self 1 hInv₀) hd)
      _ = _ := by rw [mul_one]

/-- Choose the stopping radius from the fixed dyadic sequence and sum
the scalar losses. The resulting inner bound is independent of the
finite-difference step size. -/
theorem tangentialFiniteDifference_le_of_dyadic_stopping (R : ℝ) (F : ℝ → ℝ)
    {A d t q : ℝ} (hA : 0 ≤ A) (hd : 0 < d) (ht₀ : 0 < |t|) (ht : |t| < d / 32)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 4)
    (hterminal : ∀ r ∈ Set.Ico R (R + d), F r ≤ A / |t|)
    (hstep : ∀ r ∈ Set.Ico R (R + d), ∀ r' ∈ Set.Ico R (R + d),
      8 * |t| < r' - r → F r ≤ q * F r' + A / (r' - r)) :
    F R ≤ 32 * (A / d) := by
  obtain ⟨m, _, _, hstop, hgap⟩ := exists_tangentialDyadicStopping R hd ht₀ ht
  let g (i : ℕ) := F (tangentialDyadicRadius R d i)
  have hTerminal : g m ≤ A / |t| := hterminal _ (tangentialDyadicRadius_mem_Ico R hd m)
  have hStep (i : ℕ) (hi : i < m) :
      g i ≤ q * g (i + 1) + A / (d / (2 : ℝ) ^ (i + 1)) := by
    have h := hstep _ (tangentialDyadicRadius_mem_Ico R hd i)
      _ (tangentialDyadicRadius_mem_Ico R hd (i + 1)) (hgap i hi).2
    rw [tangentialDyadicRadius_succ_sub] at h
    exact h
  have h := finiteDifference_le_of_dyadic_recurrence hA hd ht₀ hq hq₁ hstop hTerminal hStep
  simpa only [g, tangentialDyadicRadius_zero] using h

end Schauder.Analyticity
