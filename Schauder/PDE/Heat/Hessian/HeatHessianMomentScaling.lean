import Schauder.PDE.Heat.Kernel.HeatKernelHessianScaling
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace Schauder

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

/-- The weighted scalar moment of the spatial heat-kernel Hessian is its
unit-time moment multiplied by `t ^ ((α : ℝ) / 2 - 1)`. -/
theorem integral_norm_heatKernel_hessian_mul_rpow_eq_scaled_unit
    {N : ℕ} {t : ℝ} (ht : 0 < t) (α : ℝ≥0) (v w : Vec N) :
    (∫ x : Vec N, ‖(fderiv ℝ (fderiv ℝ (heatKernel t)) x v) w‖ *
        ‖x‖ ^ (α : ℝ) ∂volume) =
      t ^ ((α : ℝ) / 2 - 1) *
        (∫ x : Vec N, ‖(fderiv ℝ (fderiv ℝ (heatKernel 1)) x v) w‖ *
          ‖x‖ ^ (α : ℝ) ∂volume) := by
  let a : ℝ := Real.sqrt t
  have ha : 0 < a := Real.sqrt_pos.2 ht
  have ha_sq : a ^ 2 = t := Real.sq_sqrt ht.le
  let c : ℝ := a ^ (-((N : ℝ) + 2))
  have hc : 0 ≤ c := Real.rpow_nonneg ha.le _
  let moment (s : ℝ) (x : Vec N) : ℝ :=
    ‖(fderiv ℝ (fderiv ℝ (heatKernel s)) x v) w‖ * ‖x‖ ^ (α : ℝ)
  have hessian_scale : a⁻¹ ^ N * t⁻¹ = c := by
    change a⁻¹ ^ N * t⁻¹ = a ^ (-((N : ℝ) + 2))
    rw [Real.rpow_neg ha.le, Real.rpow_add ha, Real.rpow_natCast, Real.rpow_two,
      ha_sq, inv_pow]
    simp only [mul_inv_rev, mul_comm]
  have weight_scale (u : Vec N) :
      ‖a • u‖ ^ (α : ℝ) = a ^ (α : ℝ) * ‖u‖ ^ (α : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      Real.mul_rpow ha.le (norm_nonneg u)]
  have pointwise_scale (u : Vec N) :
      moment t (a • u) = (c * a ^ (α : ℝ)) * moment 1 u := by
    have hcancel : a⁻¹ • (a • u) = u := by
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    have hH :
        (fderiv ℝ (fderiv ℝ (heatKernel t)) (a • u) v) w =
          (a⁻¹ ^ N * t⁻¹) *
            ((fderiv ℝ (fderiv ℝ (heatKernel 1)) (a⁻¹ • (a • u)) v) w) :=
      fderiv_fderiv_heatKernel_eq_scaled_unit ht (a • u) v w
    rw [hcancel, hessian_scale] at hH
    dsimp only [moment]
    rw [hH, norm_mul, Real.norm_eq_abs, abs_of_nonneg hc, weight_scale]
    ring
  have hdim : Module.finrank ℝ (Vec N) = N := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N
    simp
  have change_variables :
      (∫ u : Vec N, moment t (a • u) ∂volume) =
        (a ^ N)⁻¹ * (∫ x : Vec N, moment t x ∂volume) := by
    rw [integral_comp_smul_of_nonneg (μ := (volume : Measure (Vec N)))
      (f := moment t) (R := a) (hR := ha.le)]
    simp [hdim, smul_eq_mul]
  have combined_scale : a ^ N * (c * a ^ (α : ℝ)) = t ^ ((α : ℝ) / 2 - 1) := by
    have hexp :
        (N : ℝ) + (-((N : ℝ) + 2) + (α : ℝ)) = 2 * ((α : ℝ) / 2 - 1) := by
      ring
    change a ^ N * (a ^ (-((N : ℝ) + 2)) * a ^ (α : ℝ)) = _
    rw [← Real.rpow_natCast, ← Real.rpow_add ha, ← Real.rpow_add ha, hexp,
      Real.rpow_mul ha.le, Real.rpow_two, ha_sq]
  change (∫ x : Vec N, moment t x ∂volume) =
    t ^ ((α : ℝ) / 2 - 1) * (∫ u : Vec N, moment 1 u ∂volume)
  calc
    (∫ x : Vec N, moment t x ∂volume) =
        a ^ N * (∫ u : Vec N, moment t (a • u) ∂volume) := by
      rw [change_variables, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N ha.ne'), one_mul]
    _ = a ^ N * ((c * a ^ (α : ℝ)) * (∫ u : Vec N, moment 1 u ∂volume)) := by
      simp_rw [pointwise_scale]
      rw [integral_const_mul]
    _ = t ^ ((α : ℝ) / 2 - 1) * (∫ u : Vec N, moment 1 u ∂volume) := by
      rw [← mul_assoc, combined_scale]

end Schauder
