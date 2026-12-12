import Schauder.Estimates.Translation.Trace.TraceScaleDerivatives
import Schauder.Estimates.Translation.Trace.TraceDerivativeKernel
import Schauder.PDE.Heat.Convolution.HolderKernelCancellation

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open MeasureTheory
open scoped Convolution NNReal

/-- Rescaling the integration variable isolates the extra weight of order `j`. -/
theorem scaledTraceProfile_convolution_eq {n : ℕ} (j : ℕ) (ψ : Vec n → ℝ)
    (F : Vec n → E) {r : ℝ} (hr : 0 < r) (y : Vec n) :
    (scaledTraceProfile j ψ r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) y =
      (r ^ j)⁻¹ • ∫ z : Vec n, ψ z • F (y - r • z) := by
  let g (x : Vec n) : E := ψ (r⁻¹ • x) • F (y - x)
  have hdim : Module.finrank ℝ (Vec n) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  have hrescale : (∫ z : Vec n, g (r • z)) = (r ^ n)⁻¹ • ∫ x : Vec n, g x := by
    simpa only [hdim] using
      (Measure.integral_comp_smul_of_nonneg (volume : Measure (Vec n)) g r
        (hR := hr.le))
  have hscaled : (fun z : Vec n => g (r • z)) = fun z => ψ z • F (y - r • z) := by
    funext z
    have hcancel : r⁻¹ • (r • z) = z := by
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    simp only [g, hcancel]
  have hintegral : (∫ x : Vec n, g x) = r ^ n • ∫ z : Vec n, ψ z • F (y - r • z) := by
    rw [hscaled] at hrescale
    rw [hrescale, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hr.ne'), one_smul]
  have hweight : (r ^ (n + j))⁻¹ * r ^ n = (r ^ j)⁻¹ := by
    rw [pow_add]
    field_simp [pow_ne_zero n hr.ne', pow_ne_zero j hr.ne'] <;> ring
  calc
    (scaledTraceProfile j ψ r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) y =
        (r ^ (n + j))⁻¹ • ∫ x : Vec n, g x := by
      change (∫ x : Vec n, scaledTraceProfile j ψ r x • F (y - x)) = _
      rw [← integral_smul]
      simp only [scaledTraceProfile, g, smul_smul]
    _ = (r ^ j)⁻¹ • ∫ z : Vec n, ψ z • F (y - r • z) := by
      rw [hintegral, smul_smul, hweight]

/-- A profile of integral zero is controlled by its absolute Hölder moment. -/
theorem norm_scaledTraceProfile_convolution_le {n : ℕ} (j : ℕ) {ψ : Vec n → ℝ}
    (hs : Continuous ψ) (hc : HasCompactSupport ψ) (hz : (∫ z, ψ z) = 0)
    {K α : ℝ≥0} (hα : 0 < α) {F : Vec n → E} (hF : HolderWith K α F)
    {r : ℝ} (hr : 0 < r) (y : Vec n) :
    ‖(scaledTraceProfile j ψ r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) y‖ ≤
      ((K : ℝ) * r ^ ((α : ℝ) - (j : ℝ))) * ∫ z, |ψ z| * ‖z‖ ^ (α : ℝ) := by
  have hψ : Integrable ψ := hs.integrable_of_hasCompactSupport hc
  have hpower : Continuous (fun z : Vec n => ‖z‖ ^ (α : ℝ)) :=
    (Real.continuous_rpow_const (NNReal.coe_nonneg α)).comp continuous_norm
  have hmomentSupport : HasCompactSupport (fun z => |ψ z| * ‖z‖ ^ (α : ℝ)) :=
    hc.abs.mul_right
  have hmoment : Integrable (fun z => |ψ z| * ‖z‖ ^ (α : ℝ)) :=
    (hs.abs.mul hpower).integrable_of_hasCompactSupport hmomentSupport
  have hcancel := norm_integral_sub_smul_le_holder_moment hα hF hψ hz hmoment r hr.le y
  have hweight : 0 ≤ (r ^ j)⁻¹ := inv_nonneg.mpr (pow_nonneg hr.le j)
  rw [scaledTraceProfile_convolution_eq j ψ F hr y, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hweight]
  calc
    (r ^ j)⁻¹ * ‖∫ z : Vec n, ψ z • F (y - r • z)‖ ≤
        (r ^ j)⁻¹ * (((K : ℝ) * r ^ (α : ℝ)) * ∫ z, |ψ z| * ‖z‖ ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left hcancel hweight
    _ = ((K : ℝ) * r ^ ((α : ℝ) - (j : ℝ))) * ∫ z, |ψ z| * ‖z‖ ^ (α : ℝ) := by
      rw [Real.rpow_sub hr, Real.rpow_natCast, div_eq_mul_inv]
      ring

end Schauder
