import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffLongTimeAssembly
import Schauder.PDE.Heat.Kernel.HeatScaleIntegral

namespace Schauder

open MeasureTheory Set
open scoped Interval

/-- The exact reciprocal integral gives a Hölder bound for the long square-time weight. -/
theorem integral_scalarCutoff_squareTime_longWeight_le_holder {α δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (∫ s in Set.Ioc δ 1, δ / s) ≤ δ ^ α / (1 - α) := by
  have hzero : (0 : ℝ) ∉ [[δ, 1]] := by
    rw [uIcc_of_le hδ₁]
    intro h
    exact (not_le_of_gt hδ₀) h.1
  have hvalue : (∫ s in Set.Ioc δ 1, δ / s) = δ * Real.log (1 / δ) := by
    calc
      (∫ s in Set.Ioc δ 1, δ / s) = (∫ s : ℝ in δ..1, δ / s) :=
        (intervalIntegral.integral_of_le hδ₁).symm
      _ = (∫ s : ℝ in δ..1, δ * s⁻¹) := by simp only [div_eq_mul_inv]
      _ = δ * Real.log (1 / δ) := by
        rw [intervalIntegral.integral_const_mul, integral_inv hzero]

  let β : ℝ := 1 - α
  have hβ : 0 < β := sub_pos.mpr hα₁
  have hq : 0 < (1 : ℝ) / δ := div_pos zero_lt_one hδ₀
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq β)
  rw [Real.log_rpow hq β] at hlog
  have hpow : δ * (1 / δ) ^ β = δ ^ α := by
    calc
      δ * (1 / δ) ^ β = δ / δ ^ β := by
        rw [Real.div_rpow zero_le_one hδ₀.le, Real.one_rpow, ← mul_div_assoc, mul_one]
      _ = δ ^ (1 - β) := by rw [Real.rpow_sub hδ₀ (1 : ℝ) β, Real.rpow_one]
      _ = δ ^ α := by rw [show 1 - β = α by dsimp [β]; ring]

  rw [hvalue]
  change δ * Real.log (1 / δ) ≤ δ ^ α / β
  apply (le_div_iff₀ hβ).2
  calc
    δ * Real.log (1 / δ) * β = δ * (β * Real.log (1 / δ)) := by ring
    _ ≤ δ * ((1 / δ) ^ β - 1) := mul_le_mul_of_nonneg_left hlog hδ₀.le
    _ ≤ δ * (1 / δ) ^ β :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hδ₀.le
    _ = δ ^ α := hpow

end Schauder
