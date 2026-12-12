import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffSquareTimeGradient
import Schauder.PDE.Heat.Convolution.HeatScalarSourceSegmentMoment
import Schauder.PDE.Heat.Hessian.HeatHessianMomentScaling
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Schauder

open MeasureTheory Set intervalIntegral

/-- Integrating the square-time cutoff majorant gives a Hölder bound without
a dimension-dependent factor. -/
theorem intervalIntegrable_and_integral_scalarCutoff_squareTime_majorant
    (α d C₀ C₁ : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hd₀ : 0 < d) (hd₁ : d ≤ 1) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    IntervalIntegrable (fun s : ℝ => min C₀ (C₁ * d / s)) volume 0 1 ∧
      (∫ s in (0 : ℝ)..1, min C₀ (C₁ * d / s)) ≤
        (C₀ + C₁ / (1 - α)) * d ^ α := by
  let f (s : ℝ) := min C₀ (C₁ * d / s)
  have hf_meas : Measurable f :=
    measurable_const.min (measurable_const.div measurable_id)
  have hconst : IntervalIntegrable (fun _ : ℝ => C₀) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hdom : Integrable (fun _ : ℝ => C₀) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    hconst.1
  have hf01 : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine hdom.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))] with s hs
    have hs₀ : 0 < s := hs.1
    have hfs : 0 ≤ f s :=
      le_min hC₀ (div_nonneg (mul_nonneg hC₁ hd₀.le) hs₀.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hfs]
    exact min_le_left _ _
  refine ⟨hf01, ?_⟩
  have hf0d : IntervalIntegrable f volume 0 d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd₀.le]
    exact hf01.1.mono_set fun s hs => ⟨hs.1, hs.2.trans hd₁⟩
  have hfd1 : IntervalIntegrable f volume d 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd₁]
    exact hf01.1.mono_set fun s hs => ⟨hd₀.trans hs.1, hs.2⟩
  have hshort : (∫ s in (0 : ℝ)..d, f s) ≤ C₀ * d := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..d, C₀ :=
        integral_mono_on hd₀.le hf0d (continuous_const.intervalIntegrable 0 d)
          (fun _ _ => min_le_left _ _)
      _ = C₀ * d := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hpos : ∀ s ∈ uIcc d 1, 0 < s := by
    intro s hs
    rw [uIcc_of_le hd₁] at hs
    exact hd₀.trans_le hs.1
  have hzero : (0 : ℝ) ∉ uIcc d 1 := fun hz => (lt_irrefl 0) (hpos 0 hz)
  have hg_cont : ContinuousOn (fun s : ℝ => C₁ * d / s) (uIcc d 1) :=
    continuousOn_const.div continuousOn_id (fun s hs => (hpos s hs).ne')
  have hlong : (∫ s in d..(1 : ℝ), f s) ≤ C₁ * d * Real.log d⁻¹ := by
    calc
      _ ≤ ∫ s in d..(1 : ℝ), C₁ * d / s :=
        integral_mono_on hd₁ hfd1 hg_cont.intervalIntegrable (fun _ _ => min_le_right _ _)
      _ = C₁ * d * Real.log d⁻¹ := by
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv hzero, one_div]
  let β : ℝ := 1 - α
  have hβ : 0 < β := sub_pos.mpr hα₁
  have hinv : 0 < d⁻¹ := inv_pos.mpr hd₀
  have hlog : Real.log d⁻¹ ≤ (d⁻¹) ^ β / β := by
    apply (le_div_iff₀ hβ).2
    rw [mul_comm (Real.log d⁻¹) β, ← Real.log_rpow hinv β]
    exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hinv β)).trans
      (sub_le_self _ zero_le_one)
  have hscale : d * (d⁻¹) ^ β = d ^ α := by
    calc
      _ = d ^ (1 : ℝ) * d ^ (-β) := by
        rw [Real.rpow_one, Real.rpow_neg hd₀.le, Real.inv_rpow hd₀.le]
      _ = d ^ α := by
        rw [← Real.rpow_add hd₀, show 1 + -β = α by dsimp [β]; ring]
  have hd_pow : d ≤ d ^ α := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hd₀ hd₁ hα₁.le : d ^ (1 : ℝ) ≤ d ^ α)
  have htail : C₁ * d * Real.log d⁻¹ ≤ (C₁ / β) * d ^ α := by
    calc
      _ ≤ C₁ * d * ((d⁻¹) ^ β / β) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg hC₁ hd₀.le)
      _ = (C₁ / β) * (d * (d⁻¹) ^ β) := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by rw [hscale]
  change (∫ s in (0 : ℝ)..1, f s) ≤ (C₀ + C₁ / β) * d ^ α
  calc
    _ = (∫ s in (0 : ℝ)..d, f s) + (∫ s in d..(1 : ℝ), f s) :=
      (integral_add_adjacent_intervals hf0d hfd1).symm
    _ ≤ C₀ * d + C₁ * d * Real.log d⁻¹ := add_le_add hshort hlong
    _ ≤ C₀ * d ^ α + (C₁ / β) * d ^ α :=
      add_le_add (mul_le_mul_of_nonneg_left hd_pow hC₀) htail
    _ = _ := (add_mul _ _ _).symm

end Schauder
