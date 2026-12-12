import Schauder.PDE.Heat.Kernel.HeatThirdDirectionalDilation
import Schauder.PDE.Heat.Hessian.HeatHessianMomentScaling

namespace Schauder

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

/-- The weighted scalar moment of the third spatial derivative in three fixed
directions is its unit-time moment multiplied by `t ^ (((α : ℝ) - 3) / 2)`. -/
theorem integral_norm_heatKernel_third_directional_mul_rpow_eq_scaled_unit
    {N : ℕ} {t : ℝ} (ht : 0 < t) (α : ℝ≥0) (u v w : Vec N) :
    let D₃ (s : ℝ) (z : Vec N) : ℝ :=
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel s))) z) u) v w
    (∫ z : Vec N, ‖D₃ t z‖ * ‖z‖ ^ (α : ℝ) ∂volume) =
      t ^ (((α : ℝ) - 3) / 2) *
        (∫ z : Vec N, ‖D₃ 1 z‖ * ‖z‖ ^ (α : ℝ) ∂volume) := by
  intro D₃
  let a : ℝ := Real.sqrt t
  have ha : 0 < a := Real.sqrt_pos.2 ht
  have ha_sq : a ^ 2 = t := Real.sq_sqrt ht.le
  let c : ℝ := a⁻¹ ^ N * a⁻¹ ^ (3 : ℕ)
  have hc : 0 ≤ c :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 ha.le) _) (pow_nonneg (inv_nonneg.2 ha.le) _)
  let moment (s : ℝ) (z : Vec N) : ℝ := ‖D₃ s z‖ * ‖z‖ ^ (α : ℝ)
  have weight_scale (ξ : Vec N) :
      ‖a • ξ‖ ^ (α : ℝ) = a ^ (α : ℝ) * ‖ξ‖ ^ (α : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      Real.mul_rpow ha.le (norm_nonneg ξ)]
  have pointwise_scale (ξ : Vec N) :
      moment t (a • ξ) = (c * a ^ (α : ℝ)) * moment 1 ξ := by
    have hcancel : a⁻¹ • (a • ξ) = ξ := by
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    have hD : D₃ t (a • ξ) = c * D₃ 1 (a⁻¹ • (a • ξ)) :=
      heatKernel_third_fderiv_apply_eq_dilation ht (a • ξ) u v w
    rw [hcancel] at hD
    dsimp only [moment]
    rw [hD, norm_mul, Real.norm_eq_abs, abs_of_nonneg hc, weight_scale]
    ring
  have hdim : Module.finrank ℝ (Vec N) = N := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N
    simp
  have change_variables :
      (∫ ξ : Vec N, moment t (a • ξ) ∂volume) =
        (a ^ N)⁻¹ * (∫ z : Vec N, moment t z ∂volume) := by
    rw [integral_comp_smul_of_nonneg (μ := (volume : Measure (Vec N)))
      (f := moment t) (R := a) (hR := ha.le)]
    simp [hdim, smul_eq_mul]
  have hvolume : a ^ N * a⁻¹ ^ N = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero N ha.ne')]
  have hthird : a⁻¹ ^ (3 : ℕ) = a ^ (-(↑(3 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg ha.le, Real.rpow_natCast, inv_pow]
  have hexp :
      -(↑(3 : ℕ) : ℝ) + (α : ℝ) = 2 * (((α : ℝ) - 3) / 2) := by
    push_cast
    ring
  have combined_scale : a ^ N * (c * a ^ (α : ℝ)) = t ^ (((α : ℝ) - 3) / 2) := by
    calc
      a ^ N * (c * a ^ (α : ℝ)) =
          (a ^ N * a⁻¹ ^ N) * (a⁻¹ ^ (3 : ℕ) * a ^ (α : ℝ)) := by
        simp only [c, mul_assoc]
      _ = t ^ (((α : ℝ) - 3) / 2) := by
        rw [hvolume, one_mul, hthird, ← Real.rpow_add ha, hexp,
          Real.rpow_mul ha.le, Real.rpow_two, ha_sq]
  change (∫ z : Vec N, moment t z ∂volume) =
    t ^ (((α : ℝ) - 3) / 2) * (∫ ξ : Vec N, moment 1 ξ ∂volume)
  calc
    (∫ z : Vec N, moment t z ∂volume) =
        a ^ N * (∫ ξ : Vec N, moment t (a • ξ) ∂volume) := by
      rw [change_variables, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N ha.ne'), one_mul]
    _ = a ^ N * (∫ ξ : Vec N, (c * a ^ (α : ℝ)) * moment 1 ξ ∂volume) := by
      exact congrArg (fun I : ℝ => a ^ N * I)
        (integral_congr_ae (Filter.Eventually.of_forall pointwise_scale))
    _ = t ^ (((α : ℝ) - 3) / 2) * (∫ ξ : Vec N, moment 1 ξ ∂volume) := by
      rw [integral_const_mul, ← mul_assoc, combined_scale]

end Schauder
