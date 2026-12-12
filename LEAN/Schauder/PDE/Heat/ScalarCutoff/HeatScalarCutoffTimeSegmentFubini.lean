import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffSquareTimeGradient
import Schauder.PDE.Heat.Convolution.HeatScalarSourceValueSegment
import Schauder.PDE.Heat.ScalarCutoff.HeatCutoffSourceFixedTimeGradient
import Schauder.PDE.Heat.Kernel.HeatGradientMomentScaling

namespace Schauder

open MeasureTheory Set
open scoped NNReal

private theorem heatKernel_one_contDiff_for_timeSegment {n : ℕ} :
    ContDiff ℝ 1 (heatKernel 1 : Vec n → ℝ) := by
  have hsq : ContDiff ℝ 1 (fun z : Vec n => ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
  have harg : ContDiff ℝ 1 (fun z : Vec n => -(‖z‖ ^ 2) / 4) := by
    simp only [div_eq_mul_inv]
    exact hsq.neg.mul contDiff_const
  have hGaussian : ContDiff ℝ 1 (heatGaussian : Vec n → ℝ) :=
    Real.contDiff_exp.comp harg
  have hprofile : (heatKernel 1 : Vec n → ℝ) =
      fun z => (∫ u : Vec n, heatGaussian u)⁻¹ * heatGaussian z := by
    funext z
    simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]
  rw [hprofile]
  exact contDiff_const.mul hGaussian

private theorem heatKernel_squareTime_fderiv_for_timeSegment
    {n : ℕ} {s : ℝ} (hs : 0 < s) (z : Vec n) :
    fderiv ℝ (heatKernel (s ^ 2)) z =
      (s⁻¹) ^ (n + 1) • fderiv ℝ (heatKernel 1) (s⁻¹ • z) := by
  let D : Vec n →L[ℝ] Vec n := s⁻¹ • ContinuousLinearMap.id ℝ (Vec n)
  have hD (w : Vec n) : D w = s⁻¹ • w := rfl
  have hdim : Module.finrank ℝ (Vec n) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  have hkernel : (heatKernel (s ^ 2) : Vec n → ℝ) =
      fun w => (s⁻¹) ^ n * heatKernel 1 (D w) := by
    funext w
    simp only [heatKernel_eq_inv_sqrt_pow_mul_unit (pow_pos hs 2), hdim, hD,
      Real.sqrt_sq_eq_abs, abs_of_pos hs, inv_pow]
  have hunit : DifferentiableAt ℝ (heatKernel 1 : Vec n → ℝ) (D z) :=
    (heatKernel_one_contDiff_for_timeSegment.differentiable one_ne_zero).differentiableAt
  have hchain := hunit.hasFDerivAt.comp z D.hasFDerivAt
  have hscaled := (hchain.const_mul ((s⁻¹) ^ n)).fderiv
  change fderiv ℝ (fun w : Vec n => (s⁻¹) ^ n * heatKernel 1 (D w)) z = _ at hscaled
  rw [hkernel, hscaled]
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, hD, map_smul, smul_smul, pow_succ]

/-- The square-time directional gradient of a bounded scalar-kernel source is
integrable jointly in time and segment position, so these integrals commute. -/
theorem integrable_and_swap_heatScalarCutoff_squareTime_gradient_segment
    {n m : ℕ} {S : Vec n → Vec m} {M : ℝ≥0}
    (hS : AEStronglyMeasurable S volume)
    (hM : ∀ᵐ y ∂volume, ‖S y‖ ≤ (M : ℝ)) (p q : Vec n) :
    let d := q - p
    let G (r : ℝ × ℝ) :=
      (2 * r.1) • (∫ y, fderiv ℝ (heatKernel (r.1 ^ 2)) (p + r.2 • d - y) d • S y)
    let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
    Integrable G (ν.prod ν) ∧
      (∫ s, (∫ θ, G (s, θ) ∂ν) ∂ν) = ∫ θ, (∫ s, G (s, θ) ∂ν) ∂ν := by
  let d := q - p
  let G (r : ℝ × ℝ) :=
    (2 * r.1) • (∫ y, fderiv ℝ (heatKernel (r.1 ^ 2)) (p + r.2 • d - y) d • S y)
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  change Integrable G (ν.prod ν) ∧
    (∫ s, (∫ θ, G (s, θ) ∂ν) ∂ν) = ∫ θ, (∫ s, G (s, θ) ∂ν) ∂ν
  letI : IsFiniteMeasure ν := ⟨by
    change ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hpos : ∀ᵐ r ∂ν.prod ν, 0 < r.1 := by
    have hmem : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    have htime : ∀ᵐ s ∂ν, 0 < s := hmem.mono fun _ hs => hs.1
    have hzero : ν {s : ℝ | ¬ (0 < s)} = 0 := ae_iff.mp htime
    have hbad : {r : ℝ × ℝ | ¬ (0 < r.1)} =
        {s : ℝ | ¬ (0 < s)} ×ˢ (univ : Set ℝ) := by
      ext r
      simp
    rw [ae_iff, hbad, Measure.prod_prod, hzero, zero_mul]
  -- The dilation formula is measurable even at nonpositive times; only its
  -- agreement with the gradient on the restricted measure is needed.
  let Q (r : ℝ × ℝ) (y : Vec n) : ℝ :=
    (r.1⁻¹) ^ (n + 1) * fderiv ℝ (heatKernel 1) (r.1⁻¹ • (p + r.2 • d - y)) d
  let P (r : ℝ × ℝ) : Vec m := ∫ y : Vec n, Q r y • hS.mk S y
  have hinv : Measurable (fun u : (ℝ × ℝ) × Vec n => u.1.1⁻¹) :=
    measurable_inv.comp (measurable_fst.comp measurable_fst)
  have hθ : Measurable (fun u : (ℝ × ℝ) × Vec n => u.1.2) :=
    measurable_snd.comp measurable_fst
  have harg : Measurable (fun u : (ℝ × ℝ) × Vec n =>
      u.1.1⁻¹ • (p + u.1.2 • d - u.2)) :=
    hinv.smul ((measurable_const.add (hθ.smul measurable_const)).sub measurable_snd)
  have hdir : Continuous (fun z : Vec n => fderiv ℝ (heatKernel 1) z d) :=
    (heatKernel_one_contDiff_for_timeSegment.continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  have hQ : Measurable (fun u : (ℝ × ℝ) × Vec n => Q u.1 u.2) :=
    (hinv.pow_const (n + 1)).mul (hdir.measurable.comp harg)
  have hprod : StronglyMeasurable (fun u : (ℝ × ℝ) × Vec n => Q u.1 u.2 • hS.mk S u.2) :=
    hQ.stronglyMeasurable.smul (hS.stronglyMeasurable_mk.comp_measurable measurable_snd)
  have hP : StronglyMeasurable P :=
    hprod.integral_prod_right' (ν := (volume : Measure (Vec n)))
  have hfactor : Measurable (fun r : ℝ × ℝ => 2 * r.1) :=
    measurable_const.mul measurable_fst
  have hmeas : AEStronglyMeasurable G (ν.prod ν) := by
    refine (hfactor.stronglyMeasurable.smul hP).aestronglyMeasurable.congr ?_
    filter_upwards [hpos] with r hr
    change (2 * r.1) • P r = (2 * r.1) •
      (∫ y, fderiv ℝ (heatKernel (r.1 ^ 2)) (p + r.2 • d - y) d • S y)
    apply congrArg (fun v : Vec m => (2 * r.1) • v)
    unfold P
    apply integral_congr_ae
    -- This spatial a.e. equality is independent of both parameters.
    filter_upwards [hS.ae_eq_mk] with y hy
    simp only [Q, heatKernel_squareTime_fderiv_for_timeSegment hr, hy, smul_apply, smul_eq_mul]
  let J := ∫ z : Vec n, ‖fderiv ℝ (heatKernel 1) z‖
  let C := 2 * (M : ℝ) * ‖d‖ * J
  have hbound : ∀ᵐ r ∂ν.prod ν, ‖G r‖ ≤ C := by
    filter_upwards [hpos] with r hr
    have hfixed := (integrable_and_norm_heatGradient_cutoffSource_fixedTime
      hS hM M.coe_nonneg (pow_pos hr 2) (p + r.2 • d) d).2
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hr] at hfixed
    have hJac : 0 ≤ 2 * r.1 := mul_nonneg (by norm_num) hr.le
    dsimp only [G]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hJac]
    calc
      _ ≤ (2 * r.1) * ((M : ℝ) * ‖d‖ * r.1⁻¹ * J) :=
        mul_le_mul_of_nonneg_left hfixed hJac
      _ = C := by
        rw [show (2 * r.1) * ((M : ℝ) * ‖d‖ * r.1⁻¹ * J) =
          (r.1 * r.1⁻¹) * C by dsimp only [C]; ring,
          mul_inv_cancel₀ hr.ne', one_mul]
  have hconst : Integrable (fun _ : ℝ × ℝ => C) (ν.prod ν) := integrable_const C
  have hG : Integrable G (ν.prod ν) := hconst.mono' hmeas hbound
  exact ⟨hG, integral_integral_swap (f := fun s θ => G (s, θ)) hG⟩

end Schauder
