import Schauder.PDE.Heat.Kernel.HeatKernelHessianScaling
import Schauder.PDE.Heat.Kernel.GaussianCancellation

namespace Schauder

open MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace

private theorem integral_heatKernel_one_hessian_apply_eq_zero {N : ℕ}
    [Nontrivial (Vec N)] (a b : Vec N) :
    (∫ x : Vec N, (fderiv ℝ (fderiv ℝ (heatKernel (N := N) 1)) x) a b) = 0 := by
  let c : ℝ := (∫ z : Vec N, heatGaussian z)⁻¹
  have hkernel : (heatKernel (N := N) 1 : Vec N → ℝ) =
      fun y => c • heatGaussian y := by
    funext y
    change heatKernel 1 y = (∫ z : Vec N, heatGaussian z)⁻¹ * heatGaussian y
    simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]
  have hid : ContDiff ℝ 2 (fun y : Vec N => y) := contDiff_id
  have hinner : ContDiff ℝ 2 (fun y : Vec N => ⟪y, y⟫) := ContDiff.inner ℝ hid hid
  have hnorm : ContDiff ℝ 2 (fun y : Vec N => ‖y‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hinner
  have harg : ContDiff ℝ 2 (fun y : Vec N => -(‖y‖ ^ 2) / 4) := by
    simp only [div_eq_mul_inv]
    exact hnorm.neg.mul contDiff_const
  have hG : ContDiff ℝ 2 (heatGaussian (N := N)) := Real.contDiff_exp.comp harg
  have hGdiff : Differentiable ℝ (heatGaussian (N := N)) :=
    hG.differentiable (by norm_num)
  have hG' : ContDiff ℝ 1 (fderiv ℝ (heatGaussian (N := N))) := by
    apply hG.fderiv_right
    norm_num
  have hD : Differentiable ℝ (fderiv ℝ (heatGaussian (N := N))) :=
    hG'.differentiable (by norm_num)
  have hfirst : fderiv ℝ (heatKernel (N := N) 1) =
      c • fderiv ℝ (heatGaussian (N := N)) := by
    rw [hkernel]
    funext y
    exact fderiv_const_smul (hGdiff y) c
  have heval (x : Vec N) :
      ((fderiv ℝ (fderiv ℝ (heatGaussian (N := N))) x) a) b =
        fderiv ℝ (fun y : Vec N => fderiv ℝ heatGaussian y b) x a := by
    let ev : (Vec N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
    have hx : HasFDerivAt (fun y : Vec N => fderiv ℝ heatGaussian y b)
        (ev.comp (fderiv ℝ (fderiv ℝ (heatGaussian (N := N))) x)) x :=
      ev.hasFDerivAt.comp x (hD x).hasFDerivAt
    change (ev.comp (fderiv ℝ (fderiv ℝ (heatGaussian (N := N))) x)) a = _
    exact congrArg (fun L : Vec N →L[ℝ] ℝ => L a) hx.fderiv.symm
  have hsecond (x : Vec N) :
      (fderiv ℝ (fderiv ℝ (heatKernel (N := N) 1)) x) a b =
        c * fderiv ℝ (fun y : Vec N => fderiv ℝ heatGaussian y b) x a := by
    rw [hfirst, fderiv_const_smul (hD x) c]
    change c * (((fderiv ℝ (fderiv ℝ (heatGaussian (N := N))) x) a) b) = _
    rw [heval]
  simp_rw [hsecond]
  rw [integral_const_mul, integral_heatGaussian_hessian_eq_zero b a, mul_zero]

/-- The spatial Hessian of the heat kernel integrates to zero in any two
directions at positive time. -/
theorem integral_heatKernel_hessian_apply_eq_zero {N : ℕ} {t : ℝ} (ht : 0 < t)
    (a b : Vec N) :
    (∫ x : Vec N, (fderiv ℝ (fderiv ℝ (heatKernel (N := N) t)) x) a b) = 0 := by
  let F : Vec N → ℝ := fun x => (fderiv ℝ (fderiv ℝ (heatKernel (N := N) 1)) x) a b
  have hscale (x : Vec N) :
      (fderiv ℝ (fderiv ℝ (heatKernel (N := N) t)) x) a b =
        (((Real.sqrt t)⁻¹) ^ N * t⁻¹) * F ((Real.sqrt t)⁻¹ • x) :=
    fderiv_fderiv_heatKernel_eq_scaled_unit ht x a b
  have hρ : 0 < (Real.sqrt t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hunit : (∫ x : Vec N, F x) = 0 := by
    rcases subsingleton_or_nontrivial (Vec N) with h | h
    · have ha : a = 0 := @Subsingleton.elim (Vec N) h a 0
      simp [F, ha]
    · exact @integral_heatKernel_one_hessian_apply_eq_zero N h a b
  simp_rw [hscale]
  rw [integral_const_mul,
    integral_comp_smul_of_nonneg (μ := (volume : Measure (Vec N))) F
      (Real.sqrt t)⁻¹ (hR := hρ.le),
    hunit]
  simp only [smul_zero, mul_zero]

end Schauder
