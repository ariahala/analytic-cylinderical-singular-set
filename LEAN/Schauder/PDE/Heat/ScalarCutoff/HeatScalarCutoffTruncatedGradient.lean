import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffSquareTimeGradient
import Schauder.PDE.Heat.ScalarCutoff.HeatCutoffSourceFixedTimeGradient
import Schauder.PDE.Heat.Kernel.HeatGradientMomentScaling

namespace Schauder

open MeasureTheory Set
open scoped NNReal

/-- The time integral of the norm of the square-time directional gradient
convolution is bounded by the truncation length times the unit-interval constant. -/
theorem integrableOn_and_integral_norm_heatGradient_cutoffSource_squareTime_truncated
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : Vec d → V} {M : ℝ≥0}
    (hF : AEStronglyMeasurable F volume) (hM : ∀ᵐ y ∂volume, ‖F y‖ ≤ (M : ℝ))
    (x e : Vec d) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    let G (s : ℝ) := (2 * s) • (∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) e • F y)
    let J := ∫ z : Vec d, ‖fderiv ℝ (heatKernel 1) z‖
    IntegrableOn G (Ioc (0 : ℝ) ρ) ∧
      (∫ s in Ioc (0 : ℝ) ρ, ‖G s‖) ≤ ρ * (2 * (M : ℝ) * ‖e‖ * J) := by
  let G (s : ℝ) := (2 * s) • (∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) e • F y)
  let J := ∫ z : Vec d, ‖fderiv ℝ (heatKernel 1) z‖
  let C := 2 * (M : ℝ) * ‖e‖ * J
  change IntegrableOn G (Ioc 0 ρ) ∧ (∫ s in Ioc 0 ρ, ‖G s‖) ≤ ρ * C
  by_cases hzero : ρ = 0
  · subst ρ
    simp [IntegrableOn]
  have hunit : IntegrableOn G (Ioo (0 : ℝ) 1) :=
    (integrableOn_and_integral_norm_heatGradient_cutoffSource_squareTime hF hM x e).1
  have hopen : IntegrableOn G (Ioo 0 ρ) := by
    refine hunit.mono_set fun s hs => ?_
    exact ⟨hs.1, hs.2.trans_le hρ₁⟩
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ ρ := by
    rw [ae_iff]
    simp
  have hsets : Ioo (0 : ℝ) ρ =ᵐ[volume] Ioc 0 ρ := by
    filter_upwards [hne] with s hsρ
    exact ⟨fun hs => ⟨hs.1, hs.2.le⟩, fun hs => ⟨hs.1, lt_of_le_of_ne hs.2 hsρ⟩⟩
  have hG : IntegrableOn G (Ioc 0 ρ) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set hsets]
    exact hopen
  have hpoint (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) ρ) : ‖G s‖ ≤ C := by
    have hfixed := (integrable_and_norm_heatGradient_cutoffSource_fixedTime
      hF hM M.coe_nonneg (pow_pos hs.1 2) x e).2
    have htime : (s ^ 2) ^ (-(1 : ℝ) / 2) = (Real.sqrt (s ^ 2))⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg (sq_nonneg s), Real.sqrt_eq_rpow]
    have hscale : (∫ z : Vec d, ‖fderiv ℝ (heatKernel (s ^ 2)) z‖) =
        (Real.sqrt (s ^ 2))⁻¹ * J := by
      simpa only [J, Real.rpow_zero, mul_one, zero_sub, htime] using
        integral_norm_heatKernel_gradient_mul_rpow_eq_scaled_unit (N := d) (pow_pos hs.1 2) 0 le_rfl
    rw [mul_assoc ((M : ℝ) * ‖e‖), ← hscale] at hfixed
    have hJac : 0 ≤ 2 * s := mul_nonneg (by norm_num) hs.1.le
    have hcancel :
        (2 * s) * (∫ z : Vec d, ‖fderiv ℝ (heatKernel (s ^ 2)) z‖) = 2 * J := by
      calc
        _ = (s * s⁻¹) * (2 * J) := by
          rw [hscale, Real.sqrt_sq_eq_abs, abs_of_pos hs.1]
          ring
        _ = 2 * J := by rw [mul_inv_cancel₀ hs.1.ne', one_mul]
    dsimp only [G]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hJac]
    calc
      _ ≤ (2 * s) * ((M : ℝ) * ‖e‖ * (∫ z : Vec d, ‖fderiv ℝ (heatKernel (s ^ 2)) z‖)) :=
        mul_le_mul_of_nonneg_left hfixed hJac
      _ = (M : ℝ) * ‖e‖ * ((2 * s) * (∫ z : Vec d, ‖fderiv ℝ (heatKernel (s ^ 2)) z‖)) := by ring
      _ = C := by rw [hcancel]; dsimp only [C]; ring
  let μ := (volume : Measure ℝ).restrict (Ioc 0 ρ)
  haveI : IsFiniteMeasure μ := ⟨by
    change (volume : Measure ℝ).restrict (Ioc 0 ρ) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  have hbound : ∀ᵐ s ∂μ, ‖G s‖ ≤ C := by
    have hmem : ∀ᵐ s ∂μ, s ∈ Ioc (0 : ℝ) ρ := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hmem] with s hs
    exact hpoint s hs
  have hconst : Integrable (fun _ : ℝ => C) μ := integrable_const C
  refine ⟨hG, ?_⟩
  change (∫ s, ‖G s‖ ∂μ) ≤ ρ * C
  calc
    _ ≤ ∫ _ : ℝ, C ∂μ := integral_mono_ae hG.norm hconst hbound
    _ = ρ * C := by
      rw [integral_const, measureReal_def]
      change ((volume : Measure ℝ).restrict (Ioc 0 ρ) univ).toReal • C = ρ * C
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hρ₀]
      rfl

end Schauder
