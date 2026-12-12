import Schauder.PDE.Heat.Kernel.HeatKernelScaling
import Schauder.PDE.Heat.Kernel.GaussianDerivatives

namespace Schauder

open MeasureTheory
open scoped RealInnerProductSpace

private theorem contDiff_heatKernel_one {N : ℕ} :
    ContDiff ℝ 2 (heatKernel 1 : Vec N → ℝ) := by
  have hid : ContDiff ℝ 2 (fun y : Vec N => y) := contDiff_id
  have hinner : ContDiff ℝ 2 (fun y : Vec N => ⟪y, y⟫) := ContDiff.inner ℝ hid hid
  have hnorm : ContDiff ℝ 2 (fun y : Vec N => ‖y‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hinner
  have harg : ContDiff ℝ 2 (fun y : Vec N => -(‖y‖ ^ 2) / 4) := by
    simp only [div_eq_mul_inv]
    exact hnorm.neg.mul contDiff_const
  have hgaussian : ContDiff ℝ 2 (heatGaussian (N := N)) :=
    Real.contDiff_exp.comp harg
  have hunit : (heatKernel 1 : Vec N → ℝ) =
      fun y => (∫ z : Vec N, heatGaussian z)⁻¹ * heatGaussian y := by
    funext y
    simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]
  rw [hunit]
  exact contDiff_const.mul hgaussian

/-- The iterated spatial Fréchet derivative scales by the inverse volume factor
and one inverse square root of time in each derivative direction. -/
theorem fderiv_fderiv_heatKernel_eq_scaled_unit {N : ℕ} {t : ℝ} (ht : 0 < t)
    (x v w : Vec N) :
    (fderiv ℝ (fderiv ℝ (heatKernel t)) x v) w =
      (((Real.sqrt t)⁻¹) ^ N * t⁻¹) *
        ((fderiv ℝ (fderiv ℝ (heatKernel 1)) ((Real.sqrt t)⁻¹ • x) v) w) := by
  let a : ℝ := (Real.sqrt t)⁻¹
  let L : Vec N →L[ℝ] Vec N := a • ContinuousLinearMap.id ℝ (Vec N)
  have hL (y : Vec N) : L y = a • y := rfl
  have hdim : Module.finrank ℝ (Vec N) = N := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N
    simp
  have hunit (y : Vec N) :
      heatKernel 1 y =
        ((Real.sqrt 1) ^ Module.finrank ℝ (Vec N))⁻¹ *
          heatKernel 1 ((Real.sqrt 1)⁻¹ • y) :=
    heatKernel_eq_inv_sqrt_pow_mul_unit zero_lt_one y
  have hscale : (heatKernel t : Vec N → ℝ) =
      fun y => a ^ N * heatKernel 1 (L y) := by
    funext y
    calc
      heatKernel t y =
          a ^ N * (((Real.sqrt 1) ^ Module.finrank ℝ (Vec N))⁻¹ *
            heatKernel 1 ((Real.sqrt 1)⁻¹ • L y)) := by
        simpa only [hdim, a, hL, inv_pow, Real.sqrt_one, one_pow, inv_one, one_smul,
          one_mul] using heatKernel_eq_inv_sqrt_pow_mul_unit ht y
      _ = a ^ N * heatKernel 1 (L y) := by rw [← hunit (L y)]
  have hC2 := contDiff_heatKernel_one (N := N)
  have hK : Differentiable ℝ (heatKernel 1 : Vec N → ℝ) :=
    hC2.differentiable (by norm_num)
  have hC1 : ContDiff ℝ 1 (fderiv ℝ (heatKernel 1 : Vec N → ℝ)) := by
    apply hC2.fderiv_right
    norm_num
  have hD : Differentiable ℝ (fderiv ℝ (heatKernel 1 : Vec N → ℝ)) :=
    hC1.differentiable (by norm_num)
  have hfirst : fderiv ℝ (heatKernel t : Vec N → ℝ) =
      fun y => (a ^ N * a) • fderiv ℝ (heatKernel 1) (L y) := by
    rw [hscale]
    funext y
    have hy :=
      ((hK (L y)).hasFDerivAt.comp y L.hasFDerivAt).const_mul (a ^ N)
    change HasFDerivAt (fun z : Vec N => a ^ N * heatKernel 1 (L z)) _ y at hy
    rw [hy.fderiv]
    ext u
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hL, map_smul, smul_eq_mul]
    ring
  have hx : HasFDerivAt
      (fun y : Vec N => (a ^ N * a) • fderiv ℝ (heatKernel 1) (L y))
      ((a ^ N * a) • (fderiv ℝ (fderiv ℝ (heatKernel 1)) (L x)).comp L) x :=
    ((hD (L x)).hasFDerivAt.comp x L.hasFDerivAt).const_smul (a ^ N * a)
  have ha2 : a * a = t⁻¹ := by
    have hs : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
    have hs0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    change (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹
    field_simp [hs0, ht.ne']
    nlinarith only [hs]
  change (fderiv ℝ (fderiv ℝ (heatKernel t : Vec N → ℝ)) x v) w =
    (a ^ N * t⁻¹) * ((fderiv ℝ (fderiv ℝ (heatKernel 1)) (L x) v) w)
  rw [hfirst, hx.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, hL, map_smul, smul_eq_mul]
  rw [← ha2]
  ring

end Schauder
