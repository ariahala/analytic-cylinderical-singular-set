import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Schauder.PDE.Heat.Hessian.HeatHessianUnitTimeSinglePoint
import Schauder.PDE.Heat.Hessian.HeatHessianSinglePointBound
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffTimeSegmentFubini

namespace Schauder

open Filter MeasureTheory Set
open scoped NNReal

private theorem continuous_heatKernel_unit_hessian_directional
    {n : ℕ} (d e : Vec n) :
    Continuous (fun z : Vec n => (fderiv ℝ (fderiv ℝ (heatKernel 1)) z d) e) := by
  have hsq : ContDiff ℝ 2 (fun z : Vec n => ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
  have harg : ContDiff ℝ 2 (fun z : Vec n => -(‖z‖ ^ 2) / 4) := by
    simp only [div_eq_mul_inv]
    exact hsq.neg.mul contDiff_const
  have hGaussian : ContDiff ℝ 2 (heatGaussian : Vec n → ℝ) :=
    Real.contDiff_exp.comp harg
  have hprofile : (heatKernel 1 : Vec n → ℝ) =
      fun z => (∫ u : Vec n, heatGaussian u)⁻¹ * heatGaussian z := by
    funext z
    simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]
  have hkernel : ContDiff ℝ 2 (heatKernel 1 : Vec n → ℝ) := by
    rw [hprofile]
    exact contDiff_const.mul hGaussian
  have hfirst : ContDiff ℝ 1 (fderiv ℝ (heatKernel 1 : Vec n → ℝ)) :=
    hkernel.fderiv_right (by norm_num)
  exact ((hfirst.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
    continuous_const

/-- For one flux direction, the square-time heat Hessian convolution is jointly
integrable in smoothing scale and segment position, and the integrals commute. -/
theorem integrable_and_swap_heatDivergence_squareTime_hessian_segment
    {n m : ℕ} (α K B : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1)
    (F : Vec n → Vec m) (hF : HolderWith K α F)
    (hB : ∀ y, ‖F y‖ ≤ (B : ℝ)) (x d e : Vec n) :
    let μ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
    let G (s r : ℝ) :=
      (2 * s) • (∫ y : Vec n,
        (fderiv ℝ (fderiv ℝ (heatKernel (s ^ 2))) (x + r • d - y) d) e • F y)
    Integrable (fun p : ℝ × ℝ => G p.1 p.2) (μ.prod μ) ∧
      (∫ s, (∫ r, G s r ∂μ) ∂μ) = ∫ r, (∫ s, G s r ∂μ) ∂μ := by
  intro μ G
  letI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hpos : ∀ᵐ p ∂μ.prod μ, 0 < p.1 := by
    have hmem : ∀ᵐ s ∂μ, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    have htime : ∀ᵐ s ∂μ, 0 < s := hmem.mono fun _ hs => hs.1
    have hzero : μ {s : ℝ | ¬ (0 < s)} = 0 := ae_iff.mp htime
    have hbad : {p : ℝ × ℝ | ¬ (0 < p.1)} =
        {s : ℝ | ¬ (0 < s)} ×ˢ (univ : Set ℝ) := by
      ext p
      simp
    rw [ae_iff, hbad, Measure.prod_prod, hzero, zero_mul]
  -- Use the scaled unit profile to obtain a measurable formula on all parameters.
  let H (z : Vec n) : ℝ := (fderiv ℝ (fderiv ℝ (heatKernel 1)) z d) e
  let Q (p : ℝ × ℝ) (y : Vec n) : ℝ :=
    (p.1⁻¹ ^ n * (p.1 ^ 2)⁻¹) * H (p.1⁻¹ • (x + p.2 • d - y))
  have hQ_eq (p : ℝ × ℝ) (hs : 0 < p.1) (y : Vec n) :
      Q p y = (fderiv ℝ (fderiv ℝ (heatKernel (p.1 ^ 2))) (x + p.2 • d - y) d) e := by
    dsimp only [Q, H]
    rw [fderiv_fderiv_heatKernel_eq_scaled_unit (pow_pos hs 2)]
    simp only [Real.sqrt_sq_eq_abs, abs_of_pos hs, inv_pow, smul_apply, smul_eq_mul] <;> ring
  have hs : Measurable (fun u : (ℝ × ℝ) × Vec n => u.1.1) :=
    measurable_fst.comp measurable_fst
  have hr : Measurable (fun u : (ℝ × ℝ) × Vec n => u.1.2) :=
    measurable_snd.comp measurable_fst
  have harg : Measurable (fun u : (ℝ × ℝ) × Vec n =>
      u.1.1⁻¹ • (x + u.1.2 • d - u.2)) :=
    (measurable_inv.comp hs).smul
      ((measurable_const.add (hr.smul measurable_const)).sub measurable_snd)
  have hH : Continuous H := continuous_heatKernel_unit_hessian_directional d e
  have hQ : Measurable (fun u : (ℝ × ℝ) × Vec n => Q u.1 u.2) :=
    (((measurable_inv.comp hs).pow_const n).mul
      (measurable_inv.comp (hs.pow_const 2))).mul (hH.measurable.comp harg)
  have hprod : StronglyMeasurable (fun u : (ℝ × ℝ) × Vec n => Q u.1 u.2 • F u.2) :=
    hQ.stronglyMeasurable.smul
      ((hF.continuous hα).stronglyMeasurable.comp_measurable measurable_snd)
  have hP : StronglyMeasurable (fun p : ℝ × ℝ => ∫ y : Vec n, Q p y • F y) :=
    hprod.integral_prod_right' (ν := (volume : Measure (Vec n)))
  have hfactor : Measurable (fun p : ℝ × ℝ => 2 * p.1) :=
    measurable_const.mul measurable_fst
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => G p.1 p.2) (μ.prod μ) := by
    refine (hfactor.stronglyMeasurable.smul hP).aestronglyMeasurable.congr ?_
    filter_upwards [hpos] with p hp
    dsimp only [G]
    apply congrArg (fun v : Vec m => (2 * p.1) • v)
    exact integral_congr_ae (Eventually.of_forall fun y =>
      congrArg (fun k : ℝ => k • F y) (hQ_eq p hp y))

  let J : ℝ := ∫ w : Vec n, ‖H w‖ * ‖w‖ ^ (α : ℝ)
  let C : ℝ := 2 * (K : ℝ) * J
  let P (s : ℝ) : ℝ := C * s ^ ((α : ℝ) - 1)
  have hαR : 0 < (α : ℝ) := by exact_mod_cast hα
  have hpow : Integrable (fun s : ℝ => s ^ ((α : ℝ) - 1)) μ := by
    have hexp : -1 < (α : ℝ) - 1 := by
      linarith only [hαR]
    have hi : IntervalIntegrable (fun s : ℝ => s ^ ((α : ℝ) - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hexp
    exact hi.1.mono_set fun _ ht => ⟨ht.1, ht.2.le⟩
  have hPtime : Integrable P μ := hpow.const_mul C
  have hpow_meas : Measurable (fun s : ℝ => s ^ ((α : ℝ) - 1)) := by
    first
    | exact measurable_id.pow_const ((α : ℝ) - 1)
    | fun_prop
  have hmajor : Integrable (fun p : ℝ × ℝ => P p.1) (μ.prod μ) := by
    have hPm : Measurable P := measurable_const.mul hpow_meas
    refine (integrable_prod_iff (hPm.comp measurable_fst).aestronglyMeasurable).2
      ⟨Eventually.of_forall fun s => integrable_const (P s), ?_⟩
    change Integrable (fun s : ℝ => ∫ _ : ℝ, ‖P s‖ ∂μ) μ
    simpa only [integral_const, smul_eq_mul] using
      hPtime.norm.const_mul (μ.real univ)
  have hbound : ∀ᵐ p ∂μ.prod μ, ‖G p.1 p.2‖ ≤ P p.1 := by
    filter_upwards [hpos] with p hp
    have hfixed := norm_heatHessian_convolution_le_singlePointMoment
      n m α hα hα₁ (p.1 ^ 2) (pow_pos hp 2) (x + p.2 • d) d e K F ⟨B, hB⟩ hF
    have hscale : (p.1 ^ (2 : ℕ)) ^ ((α : ℝ) / 2 - 1) =
        p.1 ^ ((α : ℝ) - 2) := by
      calc
        _ = (p.1 ^ (2 : ℝ)) ^ ((α : ℝ) / 2 - 1) := by
          simp only [← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast]
        _ = _ := by
          rw [← Real.rpow_mul hp.le, show (2 : ℝ) * ((α : ℝ) / 2 - 1) = (α : ℝ) - 2 by ring]
    have hpower : p.1 * p.1 ^ ((α : ℝ) - 2) = p.1 ^ ((α : ℝ) - 1) := by
      calc
        _ = p.1 ^ (1 : ℝ) * p.1 ^ ((α : ℝ) - 2) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hp, show 1 + ((α : ℝ) - 2) = (α : ℝ) - 1 by ring]
    have hJac : 0 ≤ 2 * p.1 := mul_nonneg (by norm_num) hp.le
    dsimp only [G]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hJac]
    calc
      _ ≤ (2 * p.1) * ((K : ℝ) * J * (p.1 ^ (2 : ℕ)) ^ ((α : ℝ) / 2 - 1)) :=
        mul_le_mul_of_nonneg_left hfixed hJac
      _ = P p.1 := by
        rw [hscale]
        change (2 * p.1) * ((K : ℝ) * J * p.1 ^ ((α : ℝ) - 2)) =
          C * p.1 ^ ((α : ℝ) - 1)
        rw [← hpower]
        dsimp only [C]
        ring
  have hG : Integrable (fun p : ℝ × ℝ => G p.1 p.2) (μ.prod μ) :=
    hmajor.mono' hmeas hbound
  exact ⟨hG, integral_integral_swap (f := G) hG⟩

end Schauder
