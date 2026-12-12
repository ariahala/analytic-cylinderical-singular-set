import Schauder.PDE.Heat.Kernel.HeatKernelScaling
import Schauder.PDE.Heat.Hessian.HeatHessianMomentScaling
import Schauder.PDE.Heat.Kernel.GaussianDerivatives

namespace Schauder

open MeasureTheory MeasureTheory.Measure

/-- The weighted operator-norm moment of the spatial heat-kernel gradient
is its unit-time moment multiplied by `t ^ ((β - 1) / 2)`. -/
theorem integral_norm_heatKernel_gradient_mul_rpow_eq_scaled_unit
    {N : ℕ} {t : ℝ} (ht : 0 < t) (β : ℝ) (_hβ : 0 ≤ β) :
    (∫ x : Vec N, ‖fderiv ℝ (heatKernel t) x‖ * ‖x‖ ^ β ∂volume) =
      t ^ ((β - 1) / 2) *
        (∫ x : Vec N, ‖fderiv ℝ (heatKernel 1) x‖ * ‖x‖ ^ β ∂volume) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  let a : ℝ := (Real.sqrt t)⁻¹
  have ha : 0 < a := inv_pos.mpr hs
  have hdim : Module.finrank ℝ (Vec N) = N := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N
    simp
  let D : Vec N →L[ℝ] Vec N := a • ContinuousLinearMap.id ℝ (Vec N)
  have hD (x : Vec N) : D x = a • x := rfl
  have hunit (y : Vec N) : DifferentiableAt ℝ (heatKernel 1) y := by
    have hsq : DifferentiableAt ℝ (fun z : Vec N => ‖z‖ ^ 2) y :=
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt.differentiableAt
    have hArgProfile : (fun z : Vec N => (-(1 : ℝ) / 4) * ‖z‖ ^ 2) =
        (fun z : Vec N => -(‖z‖ ^ 2) / 4) := by
      funext z
      ring
    have harg : DifferentiableAt ℝ (fun z : Vec N => -(‖z‖ ^ 2) / 4) y := by
      rw [← hArgProfile]
      exact hsq.const_mul (-(1 : ℝ) / 4)
    have hGaussian : DifferentiableAt ℝ heatGaussian y := by
      change DifferentiableAt ℝ (fun z : Vec N => Real.exp (-(‖z‖ ^ 2) / 4)) y
      exact harg.exp
    have hprofile : (heatKernel 1 : Vec N → ℝ) =
        fun z => (∫ u : Vec N, heatGaussian u ∂volume)⁻¹ * heatGaussian z := by
      funext z
      simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]
    rw [hprofile]
    exact hGaussian.const_mul _
  have hkernel : (heatKernel t : Vec N → ℝ) =
      fun x => a ^ N * heatKernel 1 (D x) := by
    funext x
    simp only [heatKernel_eq_inv_sqrt_pow_mul_unit ht, hdim, hD, a, inv_pow]
  have hgradient (x : Vec N) :
      fderiv ℝ (heatKernel t) x =
        a ^ (N + 1) • fderiv ℝ (heatKernel 1) (a • x) := by
    have hchain := (hunit (D x)).hasFDerivAt.comp x D.hasFDerivAt
    have hscaled := (hchain.const_mul (a ^ N)).fderiv
    change fderiv ℝ (fun y : Vec N => a ^ N * heatKernel 1 (D y)) x = _ at hscaled
    rw [hkernel, hscaled]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      hD, map_smul, smul_smul, pow_succ]
  have hweight (x : Vec N) : ‖x‖ ^ β = a⁻¹ ^ β * ‖a • x‖ ^ β := by
    calc
      ‖x‖ ^ β = ‖a⁻¹ • (a • x)‖ ^ β := by
        rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      _ = a⁻¹ ^ β * ‖a • x‖ ^ β := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
          Real.mul_rpow (inv_pos.mpr ha).le (norm_nonneg _)]
  let moment (u : Vec N) : ℝ := ‖fderiv ℝ (heatKernel 1) u‖ * ‖u‖ ^ β
  have hpoint (x : Vec N) :
      ‖fderiv ℝ (heatKernel t) x‖ * ‖x‖ ^ β =
        (a ^ (N + 1) * a⁻¹ ^ β) * moment (a • x) := by
    dsimp only [moment]
    rw [hgradient, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ha _), hweight]
    ring
  have hvolume :
      (∫ x : Vec N, moment (a • x) ∂volume) =
        (a ^ N)⁻¹ * (∫ u : Vec N, moment u ∂volume) := by
    rw [integral_comp_smul_of_nonneg (μ := (volume : Measure (Vec N)))
      (f := moment) (R := a) (hR := ha.le)]
    simp [hdim, smul_eq_mul]
  have hscale : (a ^ (N + 1) * a⁻¹ ^ β) * (a ^ N)⁻¹ =
      t ^ ((β - 1) / 2) := by
    calc
      _ = (a ^ N * (a ^ N)⁻¹) * (a * a⁻¹ ^ β) := by
        rw [pow_succ]
        ring
      _ = a * a⁻¹ ^ β := by
        rw [mul_inv_cancel₀ (pow_ne_zero N ha.ne'), one_mul]
      _ = (Real.sqrt t) ^ (β - 1) := by
        change (Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹)⁻¹ ^ β = _
        rw [inv_inv, Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv, mul_comm]
      _ = t ^ ((β - 1) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
        rw [show (1 / 2 : ℝ) * (β - 1) = (β - 1) / 2 by ring]
  change (∫ x : Vec N, ‖fderiv ℝ (heatKernel t) x‖ * ‖x‖ ^ β ∂volume) =
    t ^ ((β - 1) / 2) * (∫ u : Vec N, moment u ∂volume)
  simp_rw [hpoint]
  rw [integral_const_mul, hvolume, ← mul_assoc, hscale]

end Schauder
