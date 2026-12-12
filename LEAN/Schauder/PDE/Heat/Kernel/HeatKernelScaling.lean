import Schauder.PDE.Heat.Kernel.HeatKernel

namespace Schauder

open MeasureTheory

/-- At positive times, the heat kernel is a dilation of the unit-time kernel,
with the inverse volume scaling factor. -/
theorem heatKernel_eq_inv_sqrt_pow_mul_unit {N : ℕ} {t : ℝ} (ht : 0 < t) (x : Vec N) :
    heatKernel t x =
      ((Real.sqrt t) ^ Module.finrank ℝ (Vec N))⁻¹ *
        heatKernel 1 ((Real.sqrt t)⁻¹ • x) := by
  let a : ℝ := Real.sqrt t
  have ha : 0 < a := Real.sqrt_pos.2 ht
  have hdim : Module.finrank ℝ (Vec N) = N := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N
    simp
  have hprofile (y : Vec N) :
      heatGaussian (a⁻¹ • y) = Real.exp (-(‖y‖ ^ 2) / (4 * t)) :=
    heatGaussian_inv_sqrt_smul ht y
  let I : ℝ := ∫ y : Vec N, heatGaussian y
  let J : ℝ := ∫ y : Vec N, Real.exp (-(‖y‖ ^ 2) / (4 * t))
  have hmass : J = a ^ N * I := by
    change (∫ y : Vec N, Real.exp (-(‖y‖ ^ 2) / (4 * t))) =
      a ^ N * (∫ y : Vec N, heatGaussian y)
    simp_rw [← hprofile]
    -- Precomposing by the inverse dilation multiplies the integral by `a ^ N`.
    simpa only [hdim, smul_eq_mul] using
      (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Vec N))
        (heatGaussian (N := N)) ha.le)
  have hkernel : heatKernel t x = J⁻¹ * Real.exp (-(‖x‖ ^ 2) / (4 * t)) := by
    change (a ^ N * I)⁻¹ * heatGaussian (a⁻¹ • x) =
      J⁻¹ * Real.exp (-(‖x‖ ^ 2) / (4 * t))
    rw [hmass, ← hprofile x]
  have hunit (y : Vec N) : heatKernel 1 y = I⁻¹ * heatGaussian y := by
    simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul, I]
  rw [hdim, hkernel]
  change J⁻¹ * Real.exp (-(‖x‖ ^ 2) / (4 * t)) =
    (a ^ N)⁻¹ * heatKernel 1 (a⁻¹ • x)
  rw [hmass, hunit, ← hprofile x]
  by_cases hN : N = 0
  · have hpow : a ^ N = 1 := by rw [hN, pow_zero]
    simp only [hpow, one_mul, inv_one]
  · letI : NeZero N := ⟨hN⟩
    have hI : I ≠ 0 := (heatGaussian_integral_pos (N := N)).ne'
    have hpow : a ^ N ≠ 0 := (pow_pos ha N).ne'
    field_simp [hI, hpow] <;> ring

end Schauder
