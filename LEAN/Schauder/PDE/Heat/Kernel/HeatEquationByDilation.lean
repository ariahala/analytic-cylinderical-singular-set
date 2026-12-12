import Schauder.PDE.Heat.Kernel.HeatKernelScaling
import Schauder.PDE.Heat.Kernel.HeatKernelTimeDerivative
import Schauder.PDE.Heat.Kernel.GaussianLaplacian
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Schauder

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

/-- At positive times, the time derivative of the heat kernel is the trace of its
spatial Hessian in the coordinate orthonormal basis. -/
theorem heatKernel_time_derivative_eq_coordinate_laplacian {N : ℕ} {t : ℝ}
    (ht : 0 < t) (x : Vec N) :
    let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
    deriv (fun s : ℝ => heatKernel s x) t =
      ∑ i : Fin N, fderiv ℝ
        (fun y : Vec N => fderiv ℝ (heatKernel t) y (e i)) x (e i) := by
  let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
  change deriv (fun s : ℝ => heatKernel s x) t =
    ∑ i : Fin N, fderiv ℝ (fun y : Vec N => fderiv ℝ (heatKernel t) y (e i)) x (e i)
  let a : ℝ := (Real.sqrt t)⁻¹
  let L : Vec N →L[ℝ] Vec N := a • ContinuousLinearMap.id ℝ (Vec N)
  let I : ℝ := ∫ z : Vec N, heatGaussian z
  let c : ℝ := ((Real.sqrt t) ^ Module.finrank ℝ (Vec N))⁻¹ * I⁻¹
  have hL (y : Vec N) : L y = a • y := by
    simp only [L, smul_apply, ContinuousLinearMap.id_apply]
  have hL' (y : Vec N) : HasFDerivAt (fun z : Vec N => L z) L y :=
    L.hasFDerivAt
  have hunit (y : Vec N) : heatKernel 1 y = I⁻¹ * heatGaussian y := by
    simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul, I]
  have hprofile : heatKernel t = fun y : Vec N => c * heatGaussian (L y) := by
    funext y
    rw [heatKernel_eq_inv_sqrt_pow_mul_unit ht y, hunit, hL]
    simp only [c, a, mul_assoc]

  have hGaussian : ContDiff ℝ 2 (heatGaussian (N := N)) := by
    have hbase (y : Vec N) :
        heatGaussian y = Real.exp (-(‖y‖ ^ 2) / (4 * 1)) := by
      simpa only [Real.sqrt_one, inv_one, one_smul] using
        (heatGaussian_inv_sqrt_smul (by norm_num : (0 : ℝ) < 1) y)
    have hinner : ContDiff ℝ 2 (fun y : Vec N => ⟪y, y⟫) :=
      ContDiff.inner ℝ contDiff_id contDiff_id
    rw [funext hbase]
    simp_rw [← real_inner_self_eq_norm_sq, div_eq_mul_inv]
    exact (hinner.neg.mul contDiff_const).exp
  have hgrad : ContDiff ℝ 1 (fderiv ℝ (heatGaussian (N := N))) :=
    hGaussian.fderiv_right (by norm_num)
  let g (i : Fin N) (y : Vec N) : ℝ := fderiv ℝ heatGaussian y (e i)
  have hg (i : Fin N) : Differentiable ℝ (g i) := by
    have hi : ContDiff ℝ 1 (g i) := hgrad.clm_apply contDiff_const
    exact hi.differentiable one_ne_zero

  -- Record the first derivative as a function so it can be rewritten under `fderiv`.
  have hfirst (i : Fin N) :
      (fun y : Vec N => fderiv ℝ (heatKernel t) y (e i)) =
        fun y : Vec N => (c * a) * g i (L y) := by
    funext y
    have h : HasFDerivAt (fun z : Vec N => c * heatGaussian (L z))
        (c • (fderiv ℝ heatGaussian (L y)).comp L) y :=
      (((hGaussian.differentiable (by norm_num)) (L y)).hasFDerivAt.comp y
        (hL' y)).const_smul c
    rw [hprofile, h.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      hL, map_smul, smul_eq_mul, g, mul_assoc]
  have hsecond (i : Fin N) :
      fderiv ℝ (fun y : Vec N => fderiv ℝ (heatKernel t) y (e i)) x (e i) =
        (c * a ^ 2) * fderiv ℝ (g i) (L x) (e i) := by
    have h : HasFDerivAt (fun y : Vec N => (c * a) * g i (L y))
        ((c * a) • (fderiv ℝ (g i) (L x)).comp L) x :=
      (((hg i) (L x)).hasFDerivAt.comp x (hL' x)).const_smul (c * a)
    rw [hfirst i, h.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      hL, map_smul, smul_eq_mul, pow_two, mul_assoc]

  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg t)
  have hsq : a ^ 2 = t⁻¹ := by
    dsimp only [a]
    rw [inv_pow, Real.sq_sqrt ht.le]
  have hnorm : ‖L x‖ ^ 2 = t⁻¹ * ‖x‖ ^ 2 := by
    rw [hL, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, mul_pow, hsq]
  have hdim : Module.finrank ℝ (Vec N) = N := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N
    simp
  have htrace :
      (∑ i : Fin N, fderiv ℝ (g i) (L x) (e i)) =
        (‖L x‖ ^ 2 / 4 - (N : ℝ) / 2) * heatGaussian (L x) :=
    sum_heatGaussian_second_derivatives e (L x)
  calc
    deriv (fun s : ℝ => heatKernel s x) t =
        (‖x‖ ^ 2 / (4 * t ^ 2) - (Module.finrank ℝ (Vec N) : ℝ) / (2 * t)) *
          heatKernel t x := (hasDerivAt_heatKernel_time ht x).deriv
    _ = (c * a ^ 2) * ((‖L x‖ ^ 2 / 4 - (N : ℝ) / 2) * heatGaussian (L x)) := by
      rw [hprofile, hdim, hsq, hnorm]
      field_simp [ht.ne'] <;> ring
    _ = (c * a ^ 2) * (∑ i : Fin N, fderiv ℝ (g i) (L x) (e i)) := by
      rw [htrace]
    _ = ∑ i : Fin N, fderiv ℝ
        (fun y : Vec N => fderiv ℝ (heatKernel t) y (e i)) x (e i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => (hsecond i).symm)

end Schauder
