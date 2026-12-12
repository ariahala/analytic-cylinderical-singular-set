import Schauder.PDE.Heat.Kernel.GaussianDerivatives
import Schauder.PDE.Heat.Kernel.GaussianMoment
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The normalized heat kernel on Euclidean space
-/

namespace Schauder

open MeasureTheory

variable {N : ℕ}

/-- The heat kernel, normalized with respect to Euclidean volume at positive times. -/
noncomputable def heatKernel {N : ℕ} (t : ℝ) (x : Vec N) : ℝ :=
  ((Real.sqrt t ^ N) * (∫ z : Vec N, heatGaussian z))⁻¹ *
    heatGaussian ((Real.sqrt t)⁻¹ • x)

private theorem integrable_gaussian_of_pos_denominator [NeZero N] {d : ℝ} (hd : 0 < d) :
    Integrable (fun x : Vec N => Real.exp (-(‖x‖ ^ 2) / d)) volume := by
  have hprofile :
      (fun x : Vec N => Real.exp (-(‖x‖ ^ 2) / d)) =
        (fun x : Vec N => Real.exp (-(1 / d) * ‖x‖ ^ (2 : ℕ))) := by
    funext x
    congr 1
    ring
  rw [hprofile]
  simpa only [Real.rpow_zero, one_mul] using
    (integrable_gaussian_radial_moment (volume : Measure (Vec N))
      (a := 1 / d) (s := 0) (one_div_pos.mpr hd) le_rfl)

/-- The base Gaussian is integrable with respect to Euclidean volume. -/
theorem heatGaussian_integrable [NeZero N] :
    Integrable (heatGaussian (N := N)) volume := by
  exact integrable_gaussian_of_pos_denominator (N := N) (d := 4) (by norm_num)

/-- The normalizing integral of the base Gaussian is strictly positive. -/
theorem heatGaussian_integral_pos [NeZero N] :
    0 < ∫ z : Vec N, heatGaussian z := by
  have hpos (x : Vec N) : 0 < heatGaussian x := Real.exp_pos _
  rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) heatGaussian_integrable]
  have hsupport : Function.support (heatGaussian (N := N)) = Set.univ :=
    Set.eq_univ_of_forall fun x => (hpos x).ne'
  rw [hsupport]
  exact isOpen_univ.measure_pos (μ := (volume : Measure (Vec N))) Set.univ_nonempty

/-- At positive times, the rescaled base Gaussian has the usual heat profile. -/
theorem heatGaussian_inv_sqrt_smul {t : ℝ} (ht : 0 < t) (x : Vec N) :
    heatGaussian ((Real.sqrt t)⁻¹ • x) = Real.exp (-(‖x‖ ^ 2) / (4 * t)) := by
  rw [heatGaussian, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t)), mul_pow, inv_pow,
    Real.sq_sqrt ht.le]
  congr 1
  field_simp [ht.ne']

/-- The heat kernel is strictly positive at every spatial point at positive times. -/
theorem heatKernel_pos [NeZero N] {t : ℝ} (ht : 0 < t) (x : Vec N) :
    0 < heatKernel t x := by
  have hscale : 0 < Real.sqrt t ^ N := pow_pos (Real.sqrt_pos.2 ht) _
  unfold heatKernel
  exact mul_pos (inv_pos.mpr (mul_pos hscale (heatGaussian_integral_pos (N := N))))
    (Real.exp_pos _)

/-- The heat kernel is integrable at every positive time. -/
theorem heatKernel_integrable [NeZero N] {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernel (N := N) t) volume := by
  have hdenom : 0 < 4 * t := mul_pos (by norm_num) ht
  let c : ℝ := ((Real.sqrt t ^ N) * (∫ z : Vec N, heatGaussian z))⁻¹
  change Integrable (fun x : Vec N => c * heatGaussian ((Real.sqrt t)⁻¹ • x)) volume
  simp_rw [heatGaussian_inv_sqrt_smul ht]
  exact (integrable_gaussian_of_pos_denominator (N := N) hdenom).const_mul c

/-- The heat kernel has mass one with respect to Euclidean volume at positive times. -/
theorem heatKernel_integral_one [NeZero N] {t : ℝ} (ht : 0 < t) :
    (∫ x : Vec N, heatKernel t x) = 1 := by
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hdim : Module.finrank ℝ (Vec N) = N := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N
    simp
  have hscale :
      (∫ x : Vec N, heatGaussian ((Real.sqrt t)⁻¹ • x)) =
        Real.sqrt t ^ N * (∫ z : Vec N, heatGaussian z) := by
    simpa only [hdim, smul_eq_mul] using
      (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Vec N))
        (heatGaussian (N := N)) hsqrt.le)
  simp only [heatKernel, integral_const_mul, hscale]
  exact inv_mul_cancel₀
    (mul_pos (pow_pos hsqrt N) (heatGaussian_integral_pos (N := N))).ne'

end Schauder
