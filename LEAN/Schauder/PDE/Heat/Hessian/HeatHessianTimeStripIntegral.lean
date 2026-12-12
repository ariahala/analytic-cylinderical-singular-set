import Schauder.PDE.Heat.Hessian.HeatHessianSinglePointBound
import Schauder.PDE.Heat.Hessian.HeatHessianCancellation
import Schauder.PDE.Heat.Hessian.HeatHessianMomentScaling
import Schauder.PDE.Heat.Kernel.HeatScaleIntegral
import Mathlib.MeasureTheory.Integral.Prod

namespace Schauder

open Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal

private theorem timeStrip_gaussian_contDiff (d : ℕ) :
    ContDiff ℝ 2 (heatGaussian : Vec d → ℝ) := by
  have hsq : ContDiff ℝ 2 (fun w : Vec d => ‖w‖ ^ 2) := contDiff_id.norm_sq ℝ
  have harg : ContDiff ℝ 2 (fun w : Vec d => -(‖w‖ ^ 2) / 4) := by
    simp only [div_eq_mul_inv]
    exact hsq.neg.mul contDiff_const
  exact Real.contDiff_exp.comp harg

private theorem timeStrip_gaussian_fderiv_contDiff (d : ℕ) :
    ContDiff ℝ 1 (fderiv ℝ (heatGaussian : Vec d → ℝ)) :=
  (timeStrip_gaussian_contDiff d).fderiv_right (by norm_num)

private theorem timeStrip_unit_hessian {d : ℕ} (w a b : Vec d) :
    (fderiv ℝ (fderiv ℝ (heatKernel 1)) w a) b =
      (∫ z : Vec d, heatGaussian z)⁻¹ * (fderiv ℝ (fderiv ℝ heatGaussian) w a) b := by
  let c : ℝ := (∫ z : Vec d, heatGaussian z)⁻¹
  have hK : (heatKernel 1 : Vec d → ℝ) = fun z => c * heatGaussian z := by
    funext z
    simp only [heatKernel, c, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]
  have hG : Differentiable ℝ (heatGaussian : Vec d → ℝ) :=
    (timeStrip_gaussian_contDiff d).differentiable (by norm_num)
  have hfirst : fderiv ℝ (heatKernel 1 : Vec d → ℝ) =
      fun z => c • fderiv ℝ heatGaussian z := by
    rw [hK]
    funext z
    exact ((hG z).hasFDerivAt.const_mul c).fderiv
  have hD : DifferentiableAt ℝ (fderiv ℝ (heatGaussian : Vec d → ℝ)) w :=
    (timeStrip_gaussian_fderiv_contDiff d).differentiable (by norm_num) w
  have hw : HasFDerivAt (fun z : Vec d => c • fderiv ℝ heatGaussian z)
      (c • fderiv ℝ (fderiv ℝ (heatGaussian : Vec d → ℝ)) w) w :=
    hD.hasFDerivAt.const_smul c
  rw [hfirst, hw.fderiv]
  simp only [smul_apply, smul_eq_mul, c]

private theorem timeStrip_unit_hessian_continuous {d : ℕ} (a b : Vec d) :
    Continuous (fun w : Vec d => (fderiv ℝ (fderiv ℝ (heatKernel 1)) w a) b) := by
  have hDD : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (heatGaussian : Vec d → ℝ))) :=
    (timeStrip_gaussian_fderiv_contDiff d).fderiv_right (by norm_num)
  have ha := (ContinuousLinearMap.apply ℝ (Vec d →L[ℝ] ℝ) a).continuous.comp
    hDD.continuous
  have hb : Continuous (fun w : Vec d => (fderiv ℝ (fderiv ℝ heatGaussian) w a) b) :=
    (ContinuousLinearMap.apply ℝ ℝ b).continuous.comp ha
  simp_rw [timeStrip_unit_hessian]
  exact continuous_const.mul hb

private theorem timeStrip_integrable_hessian_moment {d : ℕ} {t s : ℝ}
    (ht : 0 < t) (hs : 0 ≤ s) (a b : Vec d) :
    Integrable (fun w : Vec d =>
      (fderiv ℝ (fderiv ℝ (heatKernel t)) w a) b * ‖w‖ ^ s) := by
  let U : Vec d → ℝ := fun w =>
    (fderiv ℝ (fderiv ℝ (heatKernel 1)) w a) b * ‖w‖ ^ s
  have hU : Integrable U := by
    rcases subsingleton_or_nontrivial (Vec d) with h | h
    · letI := h
      simp [U, show b = 0 from Subsingleton.elim b 0]
    · letI := h
      have heval (w : Vec d) :
          (fderiv ℝ (fderiv ℝ heatGaussian) w a) b =
            fderiv ℝ (fun z : Vec d => fderiv ℝ heatGaussian z b) w a := by
        have hD := (timeStrip_gaussian_fderiv_contDiff d).differentiable (by norm_num)
        have hw := ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp w
          (hD w).hasFDerivAt).fderiv
        exact (congrArg (fun L : Vec d →L[ℝ] ℝ => L a) hw).symm
      dsimp only [U]
      simp_rw [timeStrip_unit_hessian, heval, mul_assoc]
      exact (integrable_heatGaussian_hessian_moment (s := s) hs b a).const_mul
        (∫ z : Vec d, heatGaussian z)⁻¹
  let r : ℝ := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.2 ht
  have hρ : 0 < r⁻¹ := inv_pos.mpr hr
  have hdil : Integrable (fun w : Vec d => U (r⁻¹ • w)) := by
    first
    | rw [integrable_comp_smul_iff] <;> assumption
    | exact (integrable_comp_smul_iff (μ := volume) hρ.ne').2 hU
    | exact (integrable_comp_smul_iff (μ := volume) U hρ.ne').2 hU
    | exact (integrable_comp_smul_iff (μ := volume) (f := U) hρ.ne').2 hU
    | exact (integrable_comp_smul_iff (μ := volume) U r⁻¹ hρ.ne').2 hU
    | exact (Measure.integrable_comp_smul_iff (μ := volume) U hρ.ne').2 hU
  have hweight (w : Vec d) : ‖w‖ ^ s = r ^ s * ‖r⁻¹ • w‖ ^ s := by
    calc
      ‖w‖ ^ s = ‖r • (r⁻¹ • w)‖ ^ s := by
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      _ = r ^ s * ‖r⁻¹ • w‖ ^ s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
          Real.mul_rpow hr.le (norm_nonneg _)]
  have hscale (w : Vec d) :
      (fderiv ℝ (fderiv ℝ (heatKernel t)) w a) b * ‖w‖ ^ s =
        (r⁻¹ ^ d * t⁻¹ * r ^ s) * U (r⁻¹ • w) := by
    rw [fderiv_fderiv_heatKernel_eq_scaled_unit ht, hweight w]
    dsimp only [U, r]
    ring
  simp_rw [hscale]
  exact hdil.const_mul (r⁻¹ ^ d * t⁻¹ * r ^ s)

/-- The directional heat Hessian convolution at a fixed point is Bochner
integrable down to time zero, with the single-point moment coefficient. -/
theorem integrableOn_heatHessian_convolution_timeStrip
    (d q : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1)
    (T : ℝ) (hT : 0 < T) (x a b : Vec d) (L : ℝ≥0) (A : Vec d → Vec q)
    (hA_bdd : ∃ B : ℝ, ∀ y, ‖A y‖ ≤ B) (hA : HolderWith L α A) :
    let F : ℝ → Vec q := fun t =>
      ∫ y : Vec d, (fderiv ℝ (fderiv ℝ (heatKernel t)) (x - y) a) b • A y
    let M : ℝ := (L : ℝ) * (∫ w : Vec d,
      ‖(fderiv ℝ (fderiv ℝ (heatKernel 1)) w a) b‖ * ‖w‖ ^ (α : ℝ))
    IntegrableOn F (Set.Ioc 0 T) ∧
      (∫ t in Set.Ioc 0 T, ‖F t‖) ≤ M * (2 / (α : ℝ)) * T ^ ((α : ℝ) / 2) := by
  intro F M
  let S : Set ℝ := Set.Ioc 0 T
  let μ : Measure ℝ := volume.restrict S
  let H : ℝ → Vec d → ℝ := fun t w => (fderiv ℝ (fderiv ℝ (heatKernel t)) w a) b
  let m : ℝ → Vec d → ℝ := fun t w => ‖H t w‖ * ‖w‖ ^ (α : ℝ)
  let p : ℝ → ℝ := fun t => t ^ ((α : ℝ) / 2 - 1)
  let ρ : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹
  -- The scaled formula gives a measurable extension off the positive-time strip.
  let K : ℝ × Vec d → Vec q := fun z =>
    ((ρ z.1 ^ d * z.1⁻¹) * H 1 (ρ z.1 • z.2)) • (A (x - z.2) - A x)
  have hK_eq {t : ℝ} (ht : 0 < t) (w : Vec d) :
      K (t, w) = H t w • (A (x - w) - A x) := by
    change ((ρ t ^ d * t⁻¹) * H 1 (ρ t • w)) • (A (x - w) - A x) = _
    rw [show H t w = (ρ t ^ d * t⁻¹) * H 1 (ρ t • w) from
      fderiv_fderiv_heatKernel_eq_scaled_unit ht w a b]
  have hAcont := hA.continuous hα
  have hK : StronglyMeasurable K := by
    have hρ : Measurable (fun z : ℝ × Vec d => ρ z.1) :=
      (Real.continuous_sqrt.measurable.comp measurable_fst).inv
    have hv : Measurable (fun z : ℝ × Vec d => ρ z.1 • z.2) :=
      hρ.smul measurable_snd
    have hH : Measurable (fun z : ℝ × Vec d => H 1 (ρ z.1 • z.2)) :=
      (timeStrip_unit_hessian_continuous a b).measurable.comp hv
    have hρpow : Measurable (fun z : ℝ × Vec d => ρ z.1 ^ d) := by
      fun_prop
    have hinv : Measurable (fun z : ℝ × Vec d => z.1⁻¹) := measurable_fst.inv
    have hcentered : Measurable (fun z : ℝ × Vec d => A (x - z.2) - A x) :=
      (hAcont.measurable.comp (measurable_const.sub measurable_snd)).sub measurable_const
    exact (((hρpow.mul hinv).mul hH).smul hcentered).stronglyMeasurable

  have hαR : 0 < (α : ℝ) := by exact_mod_cast hα
  have hM : 0 ≤ M := mul_nonneg L.coe_nonneg <|
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg w) _)
  have htime_value : (∫ t, p t ∂μ) = (2 / (α : ℝ)) * T ^ ((α : ℝ) / 2) := by
    have hpow : Real.sqrt T ^ (α : ℝ) = T ^ ((α : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]
      congr 1
      ring
    change (∫ t in Set.Ioc 0 T, t ^ ((α : ℝ) / 2 - 1)) = _
    rw [← intervalIntegral.integral_of_le hT.le]
    simpa only [Real.sq_sqrt hT.le, hpow] using
      heat_short_scale_integral hαR (Real.sqrt_pos.2 hT)
  have hp : Integrable p μ := by
    by_contra hn
    have hz := htime_value
    rw [integral_undef hn] at hz
    exact (ne_of_gt (mul_pos (div_pos (by norm_num) hαR)
      (Real.rpow_pos_of_pos hT _))) hz.symm
  have hmajor : Integrable (fun t => M * p t) μ := hp.const_mul M

  have hm {t : ℝ} (ht : 0 < t) : Integrable (m t) := by
    have hi : Integrable (fun w : Vec d => H t w * ‖w‖ ^ (α : ℝ)) :=
      timeStrip_integrable_hessian_moment ht α.coe_nonneg a b
    have heq : (fun w : Vec d => ‖H t w * ‖w‖ ^ (α : ℝ)‖) = m t := by
      funext w
      dsimp only [m]
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
    rw [← heq]
    exact hi.norm
  have hpoint {t : ℝ} (ht : 0 < t) (w : Vec d) :
      ‖K (t, w)‖ ≤ (L : ℝ) * m t w := by
    have hd : ‖A (x - w) - A x‖ ≤ (L : ℝ) * ‖w‖ ^ (α : ℝ) := by
      have he : x - w - x = -w := by abel
      simpa only [dist_eq_norm, he, norm_neg] using hA.dist_le (x - w) x
    rw [hK_eq ht, norm_smul]
    calc
      _ ≤ ‖H t w‖ * ((L : ℝ) * ‖w‖ ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = (L : ℝ) * m t w := by dsimp only [m]; ring
  have hKi {t : ℝ} (ht : 0 < t) : Integrable (fun w : Vec d => K (t, w)) := by
    have hsection : Measurable (fun w : Vec d => (t, w)) :=
      measurable_const.prodMk measurable_id
    exact ((hm ht).const_mul (L : ℝ)).mono'
      (hK.measurable.comp hsection).aestronglyMeasurable
      (Eventually.of_forall (hpoint ht))
  have hspace {t : ℝ} (ht : 0 < t) : (∫ w : Vec d, ‖K (t, w)‖) ≤ M * p t := by
    have hscale : (∫ w : Vec d, m t w) = p t * (∫ w : Vec d, m 1 w) :=
      integral_norm_heatKernel_hessian_mul_rpow_eq_scaled_unit ht α a b
    calc
      _ ≤ ∫ w : Vec d, (L : ℝ) * m t w :=
        integral_mono (hKi ht).norm ((hm ht).const_mul (L : ℝ)) (hpoint ht)
      _ = M * p t := by
        rw [integral_const_mul, hscale]
        change (L : ℝ) * (p t * (∫ w : Vec d, m 1 w)) =
          ((L : ℝ) * (∫ w : Vec d, m 1 w)) * p t
        ring

  have hprod : Integrable K (μ.prod (volume : Measure (Vec d))) := by
    let g : ℝ × Vec d → ENNReal := fun z => ENNReal.ofReal ‖K z‖
    have hg : AEMeasurable g (μ.prod (volume : Measure (Vec d))) :=
      (ENNReal.measurable_ofReal.comp hK.norm.measurable).aemeasurable
    refine ⟨hK.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    change (∫⁻ z, g z ∂μ.prod (volume : Measure (Vec d))) < ⊤
    calc
      (∫⁻ z, g z ∂μ.prod (volume : Measure (Vec d))) =
          ∫⁻ t, ∫⁻ w : Vec d, ENNReal.ofReal ‖K (t, w)‖ ∂volume ∂μ :=
        lintegral_prod g hg
      _ ≤
          ∫⁻ t, ENNReal.ofReal (M * p t) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Ioc] with t ht
        rw [← ofReal_integral_eq_lintegral_ofReal (hKi ht.1).norm
          (Eventually.of_forall fun w => norm_nonneg (K (t, w)))]
        exact ENNReal.ofReal_le_ofReal (hspace ht.1)
      _ < ⊤ := by
        have hmajor_nonneg : ∀ᵐ t ∂μ, 0 ≤ M * p t := by
          filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Ioc] with t ht
          exact mul_nonneg hM (Real.rpow_nonneg ht.1.le _)
        rw [← ofReal_integral_eq_lintegral_ofReal hmajor hmajor_nonneg]
        exact ENNReal.ofReal_lt_top

  have hmarginal : Integrable (fun t => ∫ w : Vec d, K (t, w)) μ :=
    hprod.integral_prod_left
  have hidentify {t : ℝ} (ht : 0 < t) : (∫ w : Vec d, K (t, w)) = F t := by
    have hH : Integrable (H t) := by
      simpa only [H, Real.rpow_zero, mul_one] using
        timeStrip_integrable_hessian_moment (s := 0) ht le_rfl a b
    let G : Vec d → Vec q := fun w => H t w • A (x - w)
    obtain ⟨B, hB⟩ := hA_bdd
    have hshift : Continuous (fun w : Vec d => x - w) := continuous_const.sub continuous_id
    have hG : Integrable G := by
      refine (hH.norm.const_mul B).mono'
        (hH.aestronglyMeasurable.smul
          (hAcont.comp hshift).aestronglyMeasurable) ?_
      refine Eventually.of_forall fun w => ?_
      change ‖H t w • A (x - w)‖ ≤ B * ‖H t w‖
      rw [norm_smul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB (x - w)) (norm_nonneg _)
    have hconst : Integrable (fun w : Vec d => H t w • A x) := hH.smul_const _
    have hzero : (∫ w : Vec d, H t w) = 0 :=
      integral_heatKernel_hessian_apply_eq_zero ht a b
    have htranslate : F t = ∫ w : Vec d, G w := by
      have heq : F t = ∫ y : Vec d, G (x - y) := by
        change (∫ y : Vec d, H t (x - y) • A y) =
          ∫ y : Vec d, H t (x - y) • A (x - (x - y))
        simp_rw [show ∀ y : Vec d, x - (x - y) = y by intro y; abel]
      rw [heq]
      first
      | have hmp : MeasurePreserving (fun y : Vec d => x - y) volume volume :=
          measurePreserving_sub_left (volume : Measure (Vec d)) x
        have hGmap : AEStronglyMeasurable G
            (Measure.map (fun y : Vec d => x - y) volume) := by
          rw [hmp.map_eq]
          exact hG.aestronglyMeasurable
        rw [← integral_map hmp.measurable.aemeasurable hGmap, hmp.map_eq]
      | rw [integral_sub_left_eq_self]
      | rw [integral_sub_right_eq_self]
    simp_rw [hK_eq ht, smul_sub]
    change (∫ w : Vec d, G w - H t w • A x) = F t
    rw [integral_sub hG hconst, integral_smul_const, hzero, zero_smul, sub_zero, htranslate]

  have hF : Integrable F μ := hmarginal.congr (by
    filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Ioc] with t ht
    exact hidentify ht.1)
  refine ⟨hF, ?_⟩
  change (∫ t, ‖F t‖ ∂μ) ≤ _
  calc
    _ ≤ ∫ t, M * p t ∂μ := by
      apply integral_mono_ae hF.norm hmajor
      filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Ioc] with t ht
      exact norm_heatHessian_convolution_le_singlePointMoment
        d q α hα hα₁ t ht.1 x a b L A hA_bdd hA
    _ = M * (2 / (α : ℝ)) * T ^ ((α : ℝ) / 2) := by
      rw [integral_const_mul, htime_value]
      exact (mul_assoc M (2 / (α : ℝ)) (T ^ ((α : ℝ) / 2))).symm

end Schauder
