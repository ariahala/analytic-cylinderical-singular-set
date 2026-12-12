import Schauder.PDE.Heat.Kernel.GaussianDerivatives
import Schauder.PDE.Heat.Kernel.GaussianMoment

namespace Schauder

open MeasureTheory
open scoped RealInnerProductSpace

variable {N : ℕ} [Nontrivial (Vec N)]

private theorem integrable_poly_heatGaussian_moment {s : ℝ} (hs : 0 ≤ s)
    (p : Vec N → ℝ) (hp : Function.HasTemperateGrowth p) :
    Integrable (fun x => p x * heatGaussian x * ‖x‖ ^ s) := by
  have hG (x : Vec N) : heatGaussian x = Real.exp (-(1/4 : ℝ) * ‖x‖ ^ 2) := by
    unfold heatGaussian
    congr 1
    ring
  simpa only [hG] using integrable_gaussian_temperate_moment (volume : Measure (Vec N))
    (a := (1/4:ℝ)) (by norm_num) hs p hp

theorem integrable_heatGaussian_gradient_moment {s : ℝ} (hs : 0 ≤ s) (a : Vec N) :
    Integrable (fun x : Vec N => fderiv ℝ heatGaussian x a * ‖x‖ ^ s) := by
  simpa only [fderiv_heatGaussian_apply] using integrable_poly_heatGaussian_moment hs _
    (gaussian_first_polynomial_temperate a)

theorem integrable_heatGaussian_hessian_moment {s : ℝ} (hs : 0 ≤ s) (a b : Vec N) :
    Integrable (fun x : Vec N =>
      fderiv ℝ (fun y : Vec N => fderiv ℝ heatGaussian y a) x b * ‖x‖ ^ s) := by
  simpa only [fderiv_fderiv_heatGaussian_apply] using integrable_poly_heatGaussian_moment hs _
    (gaussian_second_polynomial_temperate a b)

theorem integrable_heatGaussian_third_moment {s : ℝ} (hs : 0 ≤ s) (a b c : Vec N) :
    Integrable (fun x : Vec N =>
      fderiv ℝ (fun y : Vec N =>
        fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z a) y b) x c * ‖x‖ ^ s) := by
  simpa only [fderiv_fderiv_fderiv_heatGaussian_apply] using integrable_poly_heatGaussian_moment hs _
    (gaussian_third_polynomial_temperate a b c)

private theorem differentiable_heatGaussian :
    Differentiable ℝ (heatGaussian : Vec N → ℝ) := by
  have h : Differentiable ℝ (fun x : Vec N => ‖x‖ ^ 2) := differentiable_id.norm_sq ℝ
  have harg : Differentiable ℝ (fun x : Vec N => (-(1 : ℝ) / 4) * ‖x‖ ^ 2) :=
    h.const_mul (-(1 : ℝ) / 4)
  convert Real.differentiable_exp.comp harg using 1
  funext x
  unfold heatGaussian
  change Real.exp _ = Real.exp _
  congr 1
  ring

theorem integral_heatGaussian_gradient_eq_zero (a : Vec N) :
    (∫ x : Vec N, fderiv ℝ heatGaussian x a) = 0 := by
  apply integral_directional_derivative_eq_zero volume
  · exact differentiable_heatGaussian
  · simpa using integrable_poly_heatGaussian_moment (N := N) (s := 0) le_rfl
      (fun _ => 1) (Function.HasTemperateGrowth.const 1)
  · simpa using integrable_heatGaussian_gradient_moment (s := 0) le_rfl a

theorem integral_heatGaussian_hessian_eq_zero (a b : Vec N) :
    (∫ x : Vec N, fderiv ℝ (fun y : Vec N => fderiv ℝ heatGaussian y a) x b) = 0 := by
  apply integral_directional_derivative_eq_zero volume
  · simp_rw [fderiv_heatGaussian_apply]
    exact ((gaussian_first_polynomial_temperate a).1.differentiable (by norm_num)).mul
      differentiable_heatGaussian
  · simpa using integrable_heatGaussian_gradient_moment (s := 0) le_rfl a
  · simpa using integrable_heatGaussian_hessian_moment (s := 0) le_rfl a b

theorem integral_heatGaussian_third_eq_zero (a b c : Vec N) :
    (∫ x : Vec N, fderiv ℝ (fun y : Vec N =>
      fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z a) y b) x c) = 0 := by
  apply integral_directional_derivative_eq_zero volume
  · simp_rw [fderiv_fderiv_heatGaussian_apply]
    exact ((gaussian_second_polynomial_temperate a b).1.differentiable (by norm_num)).mul
      differentiable_heatGaussian
  · simpa using integrable_heatGaussian_hessian_moment (s := 0) le_rfl a b
  · simpa using integrable_heatGaussian_third_moment (s := 0) le_rfl a b c

end Schauder
