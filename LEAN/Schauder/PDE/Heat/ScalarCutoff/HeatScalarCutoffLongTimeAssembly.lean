import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffShortTimeAssembly
import Schauder.PDE.Heat.Kernel.HeatScaleIntegral

namespace Schauder

open MeasureTheory Set
open scoped Interval

/-- A ratio bound on the long square-time interval gives an integrable norm
with a bound of order `d ^ α`. -/
theorem integrableOn_and_integral_norm_heatGradient_cutoffSource_squareTime_longDifference
    {E : Type*} [NormedAddCommGroup E] {W : ℝ → E} {d α C : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hα : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hW : AEStronglyMeasurable W (volume.restrict (Set.Ioc d 1)))
    (hbound : ∀ s ∈ Set.Ioc d 1, ‖W s‖ ≤ C * (d / s)) :
    IntegrableOn W (Set.Ioc d 1) ∧
      (∫ s in Set.Ioc d 1, ‖W s‖) ≤ C / (1 - α) * d ^ α := by
  have hcoef : 0 ≤ C * d ^ α := mul_nonneg hC (Real.rpow_nonneg hd.le _)
  have hpower_cont : ContinuousOn (fun s : ℝ => s ^ (-α)) [[d, 1]] := by
    intro s hs
    rw [uIcc_of_le hd1] at hs
    exact
      (continuousAt_id.rpow_const (Or.inl (ne_of_gt (hd.trans_le hs.1)))).continuousWithinAt
  have hpower_int : IntegrableOn (fun s : ℝ => s ^ (-α)) (Ioc d 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hd1).mp hpower_cont.intervalIntegrable
  have hmajorant : IntegrableOn (fun s : ℝ => (C * d ^ α) * s ^ (-α)) (Ioc d 1) :=
    hpower_int.const_mul (C * d ^ α)
  have hdom : ∀ᵐ s ∂volume.restrict (Ioc d 1), ‖W s‖ ≤ (C * d ^ α) * s ^ (-α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hd.trans hs.1
    let q : ℝ := d / s
    have hq0 : 0 < q := div_pos hd hs0
    have hq1 : q ≤ 1 := (div_le_iff₀ hs0).2 (by simpa only [one_mul] using hs.1.le)
    have hq : q ≤ q ^ α := by
      calc
        q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
        _ ≤ q ^ α := Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hα1.le
    have hqpow : q ^ α = d ^ α * s ^ (-α) := by
      change (d / s) ^ α = d ^ α * s ^ (-α)
      rw [Real.div_rpow hd.le hs0.le, Real.rpow_neg hs0.le, div_eq_mul_inv]
    calc
      ‖W s‖ ≤ C * q := hbound s hs
      _ ≤ C * q ^ α := mul_le_mul_of_nonneg_left hq hC
      _ = (C * d ^ α) * s ^ (-α) := by rw [hqpow, mul_assoc]
  have hWi : Integrable W (volume.restrict (Ioc d 1)) := hmajorant.mono' hW hdom
  have hset_eq :
      (∫ s in Ioc d 1, s ^ (-α)) = (∫ s : ℝ in d..1, s ^ (-α)) :=
    (intervalIntegral.integral_of_le hd1).symm
  have hinterval_value :
      (∫ s : ℝ in d..1, s ^ (-α)) = (1 - d ^ (1 - α)) / (1 - α) := by
    have hexp : -1 < -α := by linarith only [hα1]
    rw [integral_rpow (Or.inl hexp), Real.one_rpow, show -α + 1 = 1 - α by ring]
  have hpower_bound : (∫ s in Ioc d 1, s ^ (-α)) ≤ 1 / (1 - α) := by
    rw [hset_eq, hinterval_value]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hd.le _))
      (sub_nonneg.mpr hα1.le)
  refine ⟨hWi, ?_⟩
  calc
    (∫ s in Ioc d 1, ‖W s‖) ≤ ∫ s in Ioc d 1, (C * d ^ α) * s ^ (-α) :=
      integral_mono_ae hWi.norm hmajorant hdom
    _ = (C * d ^ α) * (∫ s in Ioc d 1, s ^ (-α)) := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ (C * d ^ α) * (1 / (1 - α)) := mul_le_mul_of_nonneg_left hpower_bound hcoef
    _ = C / (1 - α) * d ^ α := by ring

end Schauder
