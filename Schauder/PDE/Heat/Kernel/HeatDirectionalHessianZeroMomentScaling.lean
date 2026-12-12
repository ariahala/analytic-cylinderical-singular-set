import Schauder.PDE.Heat.Kernel.HeatKernelHessianScaling
import Schauder.PDE.Heat.Hessian.HeatHessianMomentScaling
import Schauder.PDE.Heat.Kernel.HeatThirdDirectionalMomentScaling

open Set Filter MeasureTheory
open scoped NNReal Interval BigOperators

namespace Schauder

theorem integral_norm_heatKernel_directional_hessian_eq_inv_time_mul_unit
    {d : ℕ} {t : ℝ} (ht : 0 < t) (u v : Vec d) :
    (∫ z : Vec d, ‖fderiv ℝ (fderiv ℝ (heatKernel t)) z u v‖ ∂volume) =
      t⁻¹ * (∫ z : Vec d, ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) z u v‖ ∂volume) := by
  let a : ℝ := Real.sqrt t
  have ha : 0 < a := Real.sqrt_pos.2 ht
  let moment (s : ℝ) (z : Vec d) : ℝ :=
    ‖fderiv ℝ (fderiv ℝ (heatKernel s)) z u v‖
  have hc : 0 ≤ a⁻¹ ^ d * t⁻¹ :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 ha.le) _) (inv_nonneg.2 ht.le)
  have pointwise_scale (ξ : Vec d) :
      moment t (a • ξ) = (a⁻¹ ^ d * t⁻¹) * moment 1 ξ := by
    have hcancel : a⁻¹ • (a • ξ) = ξ := by
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    have hH :=
      fderiv_fderiv_heatKernel_eq_scaled_unit ht (a • ξ) u v
    rw [hcancel] at hH
    dsimp only [moment]
    rw [hH, norm_mul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hdim : Module.finrank ℝ (Vec d) = d := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d
    simp
  have change_variables :
      (∫ ξ : Vec d, moment t (a • ξ) ∂volume) =
        (a ^ d)⁻¹ * (∫ z : Vec d, moment t z ∂volume) := by
    rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Vec d)))
      (f := moment t) (R := a) (hR := ha.le)]
    simp [hdim, smul_eq_mul]
  have hvolume : a ^ d * a⁻¹ ^ d = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero d ha.ne')]
  have hcombined : a ^ d * (a⁻¹ ^ d * t⁻¹) = t⁻¹ := by
    calc
      a ^ d * (a⁻¹ ^ d * t⁻¹) = (a ^ d * a⁻¹ ^ d) * t⁻¹ := by ring
      _ = t⁻¹ := by rw [hvolume, one_mul]
  change (∫ z : Vec d, moment t z ∂volume) =
    t⁻¹ * (∫ ξ : Vec d, moment 1 ξ ∂volume)
  calc
    (∫ z : Vec d, moment t z ∂volume) =
        a ^ d * (∫ ξ : Vec d, moment t (a • ξ) ∂volume) := by
      rw [change_variables, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero d ha.ne'), one_mul]
    _ = a ^ d * ((a⁻¹ ^ d * t⁻¹) *
        (∫ ξ : Vec d, moment 1 ξ ∂volume)) := by
      simp_rw [pointwise_scale]
      rw [integral_const_mul]
    _ = t⁻¹ * (∫ ξ : Vec d, moment 1 ξ ∂volume) := by
      rw [← mul_assoc, hcombined]

end Schauder
