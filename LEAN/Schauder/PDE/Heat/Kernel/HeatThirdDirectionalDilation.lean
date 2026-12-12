import Schauder.PDE.Heat.Kernel.HeatKernelHessianScaling
import Schauder.PDE.Heat.Kernel.GaussianDerivatives

namespace Schauder

open MeasureTheory
open scoped RealInnerProductSpace

private theorem contDiff_three_heatKernel_one {N : ℕ} :
    ContDiff ℝ 3 (heatKernel 1 : Vec N → ℝ) := by
  have hid : ContDiff ℝ 3 (fun y : Vec N => y) := contDiff_id
  have hinner : ContDiff ℝ 3 (fun y : Vec N => ⟪y, y⟫) :=
    ContDiff.inner ℝ hid hid
  have harg : ContDiff ℝ 3 (fun y : Vec N => -⟪y, y⟫ / 4) := by
    simp only [div_eq_mul_inv]
    exact hinner.neg.mul contDiff_const
  have hunit : (heatKernel 1 : Vec N → ℝ) =
      fun y => (∫ z : Vec N, heatGaussian z)⁻¹ * Real.exp (-⟪y, y⟫ / 4) := by
    funext y
    simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul,
      heatGaussian, real_inner_self_eq_norm_sq]
  rw [hunit]
  exact contDiff_const.mul (Real.contDiff_exp.comp harg)

private theorem differentiable_heatKernel_hessian_of_contDiff {N : ℕ}
    {f : Vec N → ℝ} (hf : ContDiff ℝ 3 f) :
    Differentiable ℝ (fderiv ℝ (fderiv ℝ f)) := by
  have hfirst : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hsecond : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
    hfirst.fderiv_right (by norm_num)
  exact hsecond.differentiable (by norm_num)

private theorem heatHessian_eval_hasFDerivAt {N : ℕ}
    {f : Vec N → ℝ} (hf : Differentiable ℝ (fderiv ℝ (fderiv ℝ f)))
    (x v w : Vec N) :
    ∃ D : Vec N →L[ℝ] ℝ,
      HasFDerivAt (fun z => (fderiv ℝ (fderiv ℝ f) z v) w) D x ∧
        ∀ u : Vec N, D u = ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x) u) v w := by
  have hv : HasFDerivAt (fun _ : Vec N => v) (0 : Vec N →L[ℝ] Vec N) x := by
    apply hasFDerivAt_const
  have hw : HasFDerivAt (fun _ : Vec N => w) (0 : Vec N →L[ℝ] Vec N) x := by
    apply hasFDerivAt_const
  have h := ((hf x).hasFDerivAt.clm_apply hv).clm_apply hw
  refine ⟨_, h, ?_⟩
  intro u
  simp

/-- The third spatial derivative scales by the inverse volume factor and
one inverse square root of time for each derivative direction. -/
theorem heatKernel_third_fderiv_apply_eq_dilation {N : ℕ} {t : ℝ} (ht : 0 < t)
    (x u v w : Vec N) :
    let a : ℝ := (Real.sqrt t)⁻¹
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel t))) x) u) v w =
      (a ^ N * a ^ 3) *
        (((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) (a • x)) u) v w) := by
  let a : ℝ := (Real.sqrt t)⁻¹
  change ((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel t))) x) u) v w =
    (a ^ N * a ^ 3) *
      (((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) (a • x)) u) v w)
  let L : Vec N →L[ℝ] Vec N := a • ContinuousLinearMap.id ℝ (Vec N)
  have hL (z : Vec N) : L z = a • z := rfl
  have hdim : Module.finrank ℝ (Vec N) = N := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N
    simp
  have hkernel : (heatKernel t : Vec N → ℝ) =
      fun z => a ^ N * heatKernel 1 (L z) := by
    funext z
    simpa only [hdim, hL, a, inv_pow] using heatKernel_eq_inv_sqrt_pow_mul_unit ht z
  have hunit := contDiff_three_heatKernel_one (N := N)
  have htSmooth : ContDiff ℝ 3 (heatKernel t : Vec N → ℝ) := by
    rw [hkernel]
    exact contDiff_const.mul (hunit.comp L.contDiff)
  have hprofile :
      (fun z : Vec N => (fderiv ℝ (fderiv ℝ (heatKernel t)) z v) w) =
        fun z => (a ^ N * t⁻¹) * (fderiv ℝ (fderiv ℝ (heatKernel 1)) (L z) v) w := by
    funext z
    simpa only [hL, a] using fderiv_fderiv_heatKernel_eq_scaled_unit ht z v w
  obtain ⟨Dt, hDt, hDt_apply⟩ :=
    heatHessian_eval_hasFDerivAt
      (differentiable_heatKernel_hessian_of_contDiff htSmooth) x v w
  obtain ⟨D1, hD1, hD1_apply⟩ :=
    heatHessian_eval_hasFDerivAt
      (differentiable_heatKernel_hessian_of_contDiff hunit) (L x) v w
  have hcomp := (hD1.comp x L.hasFDerivAt).const_smul (a ^ N * t⁻¹)
  change HasFDerivAt
    (fun z : Vec N => (a ^ N * t⁻¹) * (fderiv ℝ (fderiv ℝ (heatKernel 1)) (L z) v) w)
    ((a ^ N * t⁻¹) • D1.comp L) x at hcomp
  have ha2 : a ^ 2 = t⁻¹ := by
    change ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹
    rw [inv_pow, Real.sq_sqrt ht.le]
  calc
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel t))) x) u) v w = Dt u :=
      (hDt_apply u).symm
    _ = ((a ^ N * t⁻¹) • D1.comp L) u := by
      rw [← hDt.fderiv, hprofile, hcomp.fderiv]
    _ = (a ^ N * a ^ 3) *
        (((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) (a • x)) u) v w) := by
      simp only [ContinuousLinearMap.comp_apply, smul_apply, hL, map_smul, smul_eq_mul]
      rw [hD1_apply, hL, ← ha2]
      ring

end Schauder
