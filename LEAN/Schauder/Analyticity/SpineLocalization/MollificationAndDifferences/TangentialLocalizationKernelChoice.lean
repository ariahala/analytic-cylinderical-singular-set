import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationMollifier

/-!
# Normalized smooth even kernels on the spine
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff ENat NNReal

/-- Choose a scaled mollifier at every positive radius, with mass one and a
derivative cost bounded by the same constant times the reciprocal radius. -/
theorem exists_tangentialLocalization_kernel (n : ℕ) :
    ∃ C : ℝ≥0, ∀ {ℓ : ℝ}, 0 < ℓ → ∃ K : Vec n → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) K ∧ (∀ a, K (-a) = K a) ∧ (∀ a, 0 ≤ K a) ∧
      (∀ a ∉ Metric.closedBall 0 ℓ, K a = 0) ∧
      (∫ a in Metric.closedBall 0 ℓ, K a) = 1 ∧
      (∫ a, ‖fderiv ℝ K a‖) = ℓ⁻¹ * (C : ℝ) := by
  let χ : ContDiffBump (0 : Vec n) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let K₁ := χ.normed (volume : Measure (Vec n))
  refine ⟨⟨∫ a, ‖fderiv ℝ K₁ a‖, integral_nonneg fun a => norm_nonneg _⟩, ?_⟩
  intro ℓ hℓ
  let K (a : Vec n) := (ℓ ^ n)⁻¹ * K₁ (ℓ⁻¹ • a)
  have hK₁ : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) K₁ := χ.contDiff_normed
  have hSupport : ∀ a ∉ Metric.closedBall (0 : Vec n) ℓ, K a = 0 := by
    intro a ha
    have hn : ℓ < ‖a‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using ha
    have hs : ℓ⁻¹ • a ∉ Function.support K₁ := by
      change ℓ⁻¹ • a ∉ Function.support (χ.normed volume)
      rw [χ.support_normed_eq (μ := (volume : Measure (Vec n)))]
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)]
      change ¬ ℓ⁻¹ * ‖a‖ < 1
      rw [inv_mul_lt_iff₀ hℓ, mul_one]
      exact hn.not_gt
    change (ℓ ^ n)⁻¹ * K₁ (ℓ⁻¹ • a) = 0
    rw [Function.notMem_support.mp hs, mul_zero]
  have hscale : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun a : Vec n => ℓ⁻¹ • a) := by fun_prop
  refine ⟨K, contDiff_const.mul (hK₁.comp hscale),
    ?_, ?_, hSupport, ?_, ?_⟩
  · intro a
    simp only [K, K₁, smul_neg, ContDiffBump.normed_neg]
  · intro a
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hℓ.le n)) (χ.nonneg_normed _)
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero hSupport]
    have hvol := Measure.integral_comp_smul_of_nonneg (volume : Measure (Vec n))
      K₁ ℓ⁻¹ (hR := inv_nonneg.mpr hℓ.le)
    simp only [finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul] at hvol
    change (∫ a, (ℓ ^ n)⁻¹ * K₁ (ℓ⁻¹ • a)) = _
    rw [integral_const_mul, hvol]
    change (ℓ ^ n)⁻¹ * (ℓ ^ n * ∫ a, χ.normed volume a) = _
    rw [χ.integral_normed, mul_one, inv_mul_cancel₀ (pow_ne_zero n hℓ.ne')]
  · exact integral_norm_fderiv_dilatedKernel K₁ hℓ

end Schauder.Analyticity
