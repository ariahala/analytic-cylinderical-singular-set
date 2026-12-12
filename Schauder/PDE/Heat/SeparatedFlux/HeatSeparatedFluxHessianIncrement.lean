import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxHessianBound
import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxThirdPointBound
import Schauder.PDE.Heat.Hessian.HeatHessianSegmentIntegral
import Schauder.PDE.Heat.Hessian.HeatHessianSegmentMomentBound

namespace Schauder

open Filter MeasureTheory Set
open scoped NNReal

/-- If the flux vanishes near each point of the segment, the fixed-time
Hessian increment is controlled by the unit-time third derivative moment
in the displacement direction. -/
theorem norm_heatHessian_separatedFlux_increment_fixedTime
    {n m : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) (x x' p q : Vec n)
    {δ : ℝ} (hδ : 0 < δ) {F : Vec n → Vec m} {B : ℝ≥0}
    (hF : AEStronglyMeasurable F volume)
    (hB : ∀ᵐ y ∂volume, ‖F y‖ ≤ (B : ℝ))
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ᵐ y ∂volume.restrict {y : Vec n | ‖x + s • (x' - x) - y‖ < δ}, F y = 0) :
    ‖(∫ y : Vec n, ((fderiv ℝ (fderiv ℝ (heatKernel t)) (x' - y) p) q) • F y) -
      (∫ y : Vec n, ((fderiv ℝ (fderiv ℝ (heatKernel t)) (x - y) p) q) • F y)‖ ≤
      (B : ℝ) / δ ^ 2 * t ^ (-(1 / 2 : ℝ)) *
        (∫ w : Vec n,
          ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) w) (x' - x)) p q‖ *
            ‖w‖ ^ 2) := by
  letI : NeZero n := ⟨by omega⟩
  let d : Vec n := x' - x
  let center (s : ℝ) : Vec n := x + s • d
  let H (w : Vec n) : Vec n →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ (heatKernel t)) w p
  let κ (w : Vec n) : ℝ :=
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel t))) w) d) p q
  let C : ℝ := (B : ℝ) / δ ^ 2 * t ^ (-(1 / 2 : ℝ)) *
    (∫ w : Vec n,
      ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) w) d) p q‖ * ‖w‖ ^ 2)
  let A : Vec n → Vec m := hF.mk F
  have hA : StronglyMeasurable A := hF.stronglyMeasurable_mk
  have hFA : F =ᵐ[volume] A := hF.ae_eq_mk
  have hAB : ∀ᵐ y ∂volume, ‖A y‖ ≤ (B : ℝ) := by
    filter_upwards [hFA, hB] with y he hy
    rwa [← he]
  have hAzero (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ y ∂volume.restrict {y : Vec n | ‖center s - y‖ < δ}, A y = 0 := by
    have he : F =ᵐ[volume.restrict {y : Vec n | ‖center s - y‖ < δ}] A :=
      hFA.filter_mono (ae_mono Measure.restrict_le_self)
    filter_upwards [he, hzero s hs] with y hy hz
    exact hy.symm.trans hz
  have hconv (b : Vec n) :
      (∫ y : Vec n, H (b - y) q • F y) = ∫ y : Vec n, H (b - y) q • A y := by
    apply integral_congr_ae
    filter_upwards [hFA] with y hy
    rw [hy]
  have hx : Integrable (fun y : Vec n => H (x - y) q • A y) volume :=
    (integrable_and_norm_heatHessian_separatedFlux_fixedTime ht x p q hδ
      hA.aestronglyMeasurable hAB
      (by simpa only [center, d, zero_smul, add_zero] using hAzero 0 (by simp))).1
  have hx' : Integrable (fun y : Vec n => H (x' - y) q • A y) volume := by
    have hone : center 1 = x' := by
      simp only [center, d, one_smul, add_comm x, sub_add_cancel]
    have hz := hAzero 1 (by simp)
    rw [hone] at hz
    exact (integrable_and_norm_heatHessian_separatedFlux_fixedTime ht x' p q hδ
      hA.aestronglyMeasurable hAB hz).1

  have hsq : ContDiff ℝ 3 (fun w : Vec n => ‖w‖ ^ 2) := contDiff_id.norm_sq ℝ
  have harg : ContDiff ℝ 3 (fun w : Vec n => -(‖w‖ ^ 2) / 4) := by
    simp only [div_eq_mul_inv]
    exact hsq.neg.mul contDiff_const
  have hgaussian : ContDiff ℝ 3 (heatGaussian : Vec n → ℝ) :=
    Real.contDiff_exp.comp harg
  have hunit : ContDiff ℝ 3 (heatKernel 1 : Vec n → ℝ) := by
    rw [show (heatKernel 1 : Vec n → ℝ) =
        (fun w => (∫ u : Vec n, heatGaussian u)⁻¹ * heatGaussian w) by
      funext w
      simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]]
    exact contDiff_const.mul hgaussian
  let L : Vec n →L[ℝ] Vec n := (Real.sqrt t)⁻¹ • ContinuousLinearMap.id ℝ (Vec n)
  have ht_smooth : ContDiff ℝ 3 (heatKernel t : Vec n → ℝ) := by
    rw [show (heatKernel t : Vec n → ℝ) =
        (fun w => ((Real.sqrt t) ^ Module.finrank ℝ (Vec n))⁻¹ * heatKernel 1 (L w)) by
      funext w
      exact heatKernel_eq_inv_sqrt_pow_mul_unit ht w]
    exact contDiff_const.mul (hunit.comp L.contDiff)
  have h₁ : ContDiff ℝ 2 (fderiv ℝ (heatKernel t : Vec n → ℝ)) :=
    ht_smooth.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (heatKernel t : Vec n → ℝ))) :=
    h₁.fderiv_right (by norm_num)
  have hH : ContDiff ℝ 1 H := h₂.clm_apply contDiff_const
  have hD (w : Vec n) : fderiv ℝ H w d q = κ w := by
    let ev : (Vec n →L[ℝ] Vec n →L[ℝ] ℝ) →L[ℝ] (Vec n →L[ℝ] ℝ) :=
      ContinuousLinearMap.apply ℝ (Vec n →L[ℝ] ℝ) p
    have heval := ev.hasFDerivAt.comp w ((h₂.differentiable one_ne_zero w).hasFDerivAt)
    exact congrArg (fun D : Vec n →L[ℝ] Vec n →L[ℝ] ℝ => D d q) heval.fderiv
  have hκc : Continuous κ := by
    rw [← show (fun w => fderiv ℝ H w d q) = κ from funext hD]
    exact ((hH.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const

  let line (s : ℝ) (y : Vec n) : Vec m := κ (center s - y) • A y
  let P (y : Vec n) : (Vec n →L[ℝ] ℝ) →L[ℝ] Vec m :=
    (ContinuousLinearMap.apply ℝ ℝ q).smulRight (A y)
  have hleft (y : Vec n) :
      P y (H (x' - y) - H (x - y)) = H (x' - y) q • A y - H (x - y) q • A y := by
    change (H (x' - y) - H (x - y)) q • A y = _
    rw [ContinuousLinearMap.sub_apply, sub_smul]
  have hright (y : Vec n) (s : ℝ) :
      P y (fderiv ℝ H (x + s • (x' - x) - y) (x' - x)) = line s y := by
    change fderiv ℝ H (center s - y) d q • A y = κ (center s - y) • A y
    rw [hD]
  have hsegment :
      (∫ y : Vec n, (H (x' - y) q • A y - H (x - y) q • A y)) =
        ∫ y : Vec n, ∫ s in (0 : ℝ)..1, line s y := by
    simpa only [hleft, hright] using
      (integral_convolution_sub_eq_segment_integral (μ := volume) H hH P x' x)

  have hκi : Integrable (fun w : Vec n => ‖κ w‖) volume := by
    simpa only [NNReal.coe_zero, Real.rpow_zero, mul_one] using
      integrable_norm_heatKernel_third_directional_mul_rpow ht 0 d p q
  have hline_meas : StronglyMeasurable (fun sy : ℝ × Vec n => line sy.1 sy.2) := by
    have hc : Continuous center :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hκc.comp ((hc.comp continuous_fst).sub continuous_snd)).stronglyMeasurable.smul
      (hA.comp_measurable measurable_snd)
  have hslice (s : ℝ) :
      Integrable (line s) volume ∧
        (∫ y : Vec n, ‖line s y‖) ≤ (B : ℝ) * (∫ w : Vec n, ‖κ w‖) := by
    obtain ⟨href, href_eq⟩ := integrable_reflected_scalarKernel_and_integral_norm
      (volume : Measure (Vec n)) (center s) (fun w => ‖κ w‖) hκi
    have hnorm (w : Vec n) : ‖‖κ w‖‖ = ‖κ w‖ :=
      Real.norm_of_nonneg (norm_nonneg _)
    have htransport : (∫ y : Vec n, ‖κ (center s - y)‖) = ∫ w : Vec n, ‖κ w‖ := by
      simpa only [hnorm] using href_eq
    have hmajor := href.const_mul (B : ℝ)
    have hdom : ∀ᵐ y ∂volume, ‖line s y‖ ≤ (B : ℝ) * ‖κ (center s - y)‖ := by
      filter_upwards [hAB] with y hy
      change ‖κ (center s - y) • A y‖ ≤ _
      rw [norm_smul, mul_comm (B : ℝ)]
      exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    have hmeas : AEStronglyMeasurable (line s) volume :=
      (hκc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
        hA.aestronglyMeasurable
    have hi : Integrable (line s) volume := hmajor.mono' hmeas hdom
    refine ⟨hi, ?_⟩
    calc
      _ ≤ ∫ y : Vec n, (B : ℝ) * ‖κ (center s - y)‖ :=
        integral_mono_ae hi.norm hmajor hdom
      _ = _ := by rw [integral_const_mul, htransport]
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hconst (c : ℝ) : Integrable (fun _ : ℝ => c) μ :=
    ((continuous_const : Continuous (fun _ : ℝ => c)).intervalIntegrable 0 1).1
  have hnorm_i : Integrable (fun s : ℝ => ∫ y : Vec n, ‖line s y‖) μ := by
    refine (hconst ((B : ℝ) * (∫ w : Vec n, ‖κ w‖))).mono'
      hline_meas.norm.integral_prod_right'.aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg (line s y))]
    exact (hslice s).2
  have hprod : Integrable (fun sy : ℝ × Vec n => line sy.1 sy.2)
      (μ.prod (volume : Measure (Vec n))) :=
    (integrable_prod_iff hline_meas.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun s => (hslice s).1, hnorm_i⟩
  have hswap : (∫ y : Vec n, ∫ s in (0 : ℝ)..1, line s y) =
      ∫ s : ℝ, (∫ y : Vec n, line s y) ∂μ := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact (integral_integral_swap hprod).symm

  let I (s : ℝ) : Vec m := ∫ y : Vec n, line s y
  have hIi : Integrable I μ :=
    hnorm_i.mono' hline_meas.integral_prod_right'.aestronglyMeasurable
      (Eventually.of_forall fun s => norm_integral_le_integral_norm (line s))
  have hIb : ∀ᵐ s ∂μ, ‖I s‖ ≤ C := by
    change ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), ‖I s‖ ≤ C
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    have hz := hAzero s ⟨hs.1.le, hs.2⟩
    exact (norm_integral_le_integral_norm (line s)).trans
      (integrable_and_norm_heatThird_separatedFlux_at_point ht (center s) d p q hδ
        hA.aestronglyMeasurable hAB hz).2
  change ‖(∫ y : Vec n, H (x' - y) q • F y) - (∫ y : Vec n, H (x - y) q • F y)‖ ≤ C
  rw [hconv x', hconv x, ← integral_sub hx' hx, hsegment, hswap]
  change ‖∫ s : ℝ, I s ∂μ‖ ≤ C
  calc
    _ ≤ ∫ s : ℝ, ‖I s‖ ∂μ := norm_integral_le_integral_norm I
    _ ≤ ∫ _ : ℝ, C ∂μ := integral_mono_ae hIi.norm (hconst C) hIb
    _ = C := by
      change (∫ _ in Ioc (0 : ℝ) 1, C) = C
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const]
      simp only [sub_zero, one_smul]

end Schauder
