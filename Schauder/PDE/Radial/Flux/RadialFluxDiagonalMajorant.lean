import Schauder.PDE.Radial.Flux.RadialFluxCoordinateDivergence

open Set Filter MeasureTheory
open scoped NNReal Interval BigOperators

namespace Schauder

theorem norm_radialFlux_diagonal_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (r a : ℝ) (hr : 0 < r) (ha : |a| ≤ 1) (g b : F) : ‖r⁻¹ • (b + a ^ 2 • (g - (k : ℝ) • b))‖ ≤ r⁻¹ * (‖g‖ + ((k : ℝ) + 1) * ‖b‖) := by
  have ha2 : |a ^ 2| ≤ 1 := by
    rw [pow_two, abs_mul]
    calc
      |a| * |a| ≤ 1 * 1 :=
        mul_le_mul ha ha (abs_nonneg a) (by norm_num)
      _ = 1 := one_mul 1
  have hgsub :
      ‖g - (k : ℝ) • b‖ ≤ ‖g‖ + (k : ℝ) * ‖b‖ := by
    calc
      ‖g - (k : ℝ) • b‖ ≤ ‖g‖ + ‖(k : ℝ) • b‖ := norm_sub_le _ _
      _ = ‖g‖ + (k : ℝ) * ‖b‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  have hinner :
      ‖b + a ^ 2 • (g - (k : ℝ) • b)‖ ≤
        ‖g‖ + ((k : ℝ) + 1) * ‖b‖ := by
    calc
      ‖b + a ^ 2 • (g - (k : ℝ) • b)‖ ≤
          ‖b‖ + ‖a ^ 2 • (g - (k : ℝ) • b)‖ := norm_add_le _ _
      _ = ‖b‖ + |a ^ 2| * ‖g - (k : ℝ) • b‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖b‖ + (‖g‖ + (k : ℝ) * ‖b‖) := by
        calc
          ‖b‖ + |a ^ 2| * ‖g - (k : ℝ) • b‖ ≤
              ‖b‖ + 1 * ‖g - (k : ℝ) • b‖ :=
            add_le_add_right
              (mul_le_mul_of_nonneg_right ha2 (norm_nonneg _)) _
          _ ≤ ‖b‖ + (‖g‖ + (k : ℝ) * ‖b‖) := by
            rw [one_mul]
            exact add_le_add_right hgsub _
      _ = ‖g‖ + ((k : ℝ) + 1) * ‖b‖ := by ring
  calc
    ‖r⁻¹ • (b + a ^ 2 • (g - (k : ℝ) • b))‖ =
        r⁻¹ * ‖b + a ^ 2 • (g - (k : ℝ) • b)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    _ ≤ r⁻¹ * (‖g‖ + ((k : ℝ) + 1) * ‖b‖) :=
      mul_le_mul_of_nonneg_left hinner (le_of_lt (inv_pos.mpr hr))

end Schauder
