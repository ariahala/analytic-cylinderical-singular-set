import Schauder.PDE.Heat.Hessian.HeatHessianMomentScaling
import Schauder.PDE.Heat.Convolution.ScalarKernelReflectionTransport
import Schauder.PDE.Heat.Convolution.BoundedSourceKernelIntegral

namespace Schauder

open MeasureTheory
open scoped NNReal RealInnerProductSpace

private theorem separatedFlux_unitHessian_formula {n : ℕ} (z a b : Vec n) :
    (fderiv ℝ (fderiv ℝ (heatKernel 1)) z a) b =
      (∫ u : Vec n, heatGaussian u)⁻¹ *
        ((⟪z, b⟫ * ⟪z, a⟫ / 4 - ⟪b, a⟫ / 2) * heatGaussian z) := by
  let C : ℝ := (∫ u : Vec n, heatGaussian u)⁻¹
  have hunit : (heatKernel 1 : Vec n → ℝ) = fun u => C * heatGaussian u := by
    funext u
    simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul, C]
  have hid : ContDiff ℝ 2 (fun u : Vec n => u) := contDiff_id
  have hnorm : ContDiff ℝ 2 (fun u : Vec n => ‖u‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using ContDiff.inner ℝ hid hid
  have harg : ContDiff ℝ 2 (fun u : Vec n => -(‖u‖ ^ 2) / 4) := by
    simp only [div_eq_mul_inv]
    exact hnorm.neg.mul contDiff_const
  have hG : ContDiff ℝ 2 (heatGaussian (N := n)) := Real.contDiff_exp.comp harg
  have hU : ContDiff ℝ 2 (heatKernel 1 : Vec n → ℝ) := by
    rw [hunit]
    exact contDiff_const.mul hG
  have hDG : ContDiff ℝ 1 (fderiv ℝ (heatGaussian (N := n))) := by
    apply hG.fderiv_right
    norm_num
  have hDU : ContDiff ℝ 1 (fderiv ℝ (heatKernel 1 : Vec n → ℝ)) := by
    apply hU.fderiv_right
    norm_num
  let ev : (Vec n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
  have hEvalU : HasFDerivAt (fun u : Vec n => fderiv ℝ (heatKernel 1) u b)
      (ev.comp (fderiv ℝ (fderiv ℝ (heatKernel 1)) z)) z :=
    ev.hasFDerivAt.comp z ((hDU.differentiable (by norm_num) z).hasFDerivAt)
  have hEvalG : HasFDerivAt (fun u : Vec n => fderiv ℝ heatGaussian u b)
      (ev.comp (fderiv ℝ (fderiv ℝ heatGaussian) z)) z :=
    ev.hasFDerivAt.comp z ((hDG.differentiable (by norm_num) z).hasFDerivAt)
  have hfirst : (fun u : Vec n => fderiv ℝ (heatKernel 1) u b) =
      fun u => C * fderiv ℝ heatGaussian u b := by
    funext u
    have h := ((hG.differentiable (by norm_num) u).hasFDerivAt).const_mul C
    simp only [hunit, h.fderiv, smul_apply, smul_eq_mul]
  have hmul := hEvalG.const_mul C
  calc
    (fderiv ℝ (fderiv ℝ (heatKernel 1)) z a) b =
        fderiv ℝ (fun u : Vec n => fderiv ℝ (heatKernel 1) u b) z a :=
      (congrArg (fun L : Vec n →L[ℝ] ℝ => L a) hEvalU.fderiv).symm
    _ = C * fderiv ℝ (fun u : Vec n => fderiv ℝ heatGaussian u b) z a := by
      rw [hfirst]
      simp only [hmul.fderiv, hEvalG.fderiv, smul_apply, smul_eq_mul]
    _ = _ := by rw [fderiv_fderiv_heatGaussian_apply]

/-- The Gaussian controls the weight-two unit-time Hessian after a fixed dilation. -/
private theorem separatedFlux_unitHessian_weight_two_le {n : ℕ} (z a b : Vec n) :
    ‖(fderiv ℝ (fderiv ℝ (heatKernel 1)) z a) b‖ * ‖z‖ ^ 2 ≤
      (‖(∫ u : Vec n, heatGaussian u)⁻¹‖ * (‖a‖ * ‖b‖) * 72) *
        heatGaussian ((Real.sqrt 2)⁻¹ • z) := by
  let r : ℝ := ‖z‖
  let q : ℝ := r ^ 2 / 16
  let C : ℝ := (∫ u : Vec n, heatGaussian u)⁻¹
  let P : ℝ := ⟪z, b⟫ * ⟪z, a⟫ / 4 - ⟪b, a⟫ / 2
  have hinner (u v : Vec n) : ‖⟪u, v⟫‖ ≤ ‖u‖ * ‖v‖ := by
    simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm u v
  have hp : ‖P‖ ≤ (r ^ 2 / 4 + 1 / 2) * (‖a‖ * ‖b‖) := by
    have hprod : ‖⟪z, b⟫‖ * ‖⟪z, a⟫‖ ≤ (r * ‖b‖) * (r * ‖a‖) :=
      mul_le_mul (hinner z b) (hinner z a) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc
      ‖P‖ ≤ ‖⟪z, b⟫ * ⟪z, a⟫ / 4‖ + ‖⟪b, a⟫ / 2‖ := norm_sub_le _ _
      _ = ‖⟪z, b⟫‖ * ‖⟪z, a⟫‖ / 4 + ‖⟪b, a⟫‖ / 2 := by
        norm_num [norm_div, norm_mul, Real.norm_eq_abs]
      _ ≤ (r * ‖b‖) * (r * ‖a‖) / 4 + (‖b‖ * ‖a‖) / 2 :=
        add_le_add (div_le_div_of_nonneg_right hprod (by norm_num))
          (div_le_div_of_nonneg_right (hinner b a) (by norm_num))
      _ = _ := by ring
  have hq : 0 ≤ q := div_nonneg (sq_nonneg r) (by norm_num)
  have hr : r ^ 2 ≤ 16 * Real.exp q := by
    have he := Real.add_one_le_exp q
    change r ^ 2 / 16 + 1 ≤ _ at he
    linarith only [he]
  have hr₂ : r ^ 2 ≤ 16 * Real.exp (2 * q) :=
    hr.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hq])) (by norm_num))
  have hr₄ : r ^ 4 ≤ 256 * Real.exp (2 * q) := by
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ ≤ (16 * Real.exp q) ^ 2 := pow_le_pow_left₀ (sq_nonneg r) hr 2
      _ = 256 * Real.exp (2 * q) := by rw [two_mul q, Real.exp_add]; ring
  have hpoly : r ^ 4 / 4 + r ^ 2 / 2 ≤ 72 * Real.exp (2 * q) := by
    linarith only [hr₂, hr₄]
  have hG : 0 ≤ heatGaussian z := (Real.exp_pos _).le
  have hGnorm : ‖heatGaussian z‖ = heatGaussian z := by
    rw [Real.norm_eq_abs, abs_of_nonneg hG]
  have he : Real.exp (2 * q) * heatGaussian z =
      heatGaussian ((Real.sqrt 2)⁻¹ • z) := by
    rw [heatGaussian_inv_sqrt_smul (by norm_num : 0 < (2 : ℝ)) z,
      heatGaussian, ← Real.exp_add]
    congr 1
    dsimp [q, r]
    ring
  change ‖(fderiv ℝ (fderiv ℝ (heatKernel 1)) z a) b‖ * r ^ 2 ≤ _
  calc
    _ = ‖C‖ * ‖P‖ * heatGaussian z * r ^ 2 := by
      rw [separatedFlux_unitHessian_formula, norm_mul, norm_mul, hGnorm]
      change ‖C‖ * (‖P‖ * heatGaussian z) * r ^ 2 = _
      ring
    _ ≤ ‖C‖ * ((r ^ 2 / 4 + 1 / 2) * (‖a‖ * ‖b‖)) * heatGaussian z * r ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) hG)
        (sq_nonneg r)
    _ = ‖C‖ * (‖a‖ * ‖b‖) * (r ^ 4 / 4 + r ^ 2 / 2) * heatGaussian z := by ring
    _ ≤ ‖C‖ * (‖a‖ * ‖b‖) * (72 * Real.exp (2 * q)) * heatGaussian z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpoly (mul_nonneg (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) hG
    _ = _ := by
      change _ = (‖C‖ * (‖a‖ * ‖b‖) * 72) * heatGaussian ((Real.sqrt 2)⁻¹ • z)
      rw [← he]
      ring

/-- A bounded flux that vanishes almost everywhere within distance `δ` of `x`
has a fixed-time Hessian convolution bound given by the unit-time second moment. -/
theorem integrable_and_norm_heatHessian_separatedFlux_fixedTime
    {n m : ℕ} [NeZero n] {t : ℝ} (ht : 0 < t) (x a b : Vec n)
    {δ : ℝ} (hδ : 0 < δ) {F : Vec n → Vec m} {B : ℝ≥0}
    (hF : AEStronglyMeasurable F volume)
    (hB : ∀ᵐ y ∂volume, ‖F y‖ ≤ (B : ℝ))
    (hzero : ∀ᵐ y ∂volume.restrict {y : Vec n | ‖x - y‖ < δ}, F y = 0) :
    Integrable (fun y : Vec n => ((fderiv ℝ (fderiv ℝ (heatKernel t)) (x - y) a) b) • F y)
        volume ∧
      ‖∫ y : Vec n, ((fderiv ℝ (fderiv ℝ (heatKernel t)) (x - y) a) b) • F y ∂volume‖ ≤
        (B : ℝ) / δ ^ 2 *
          (∫ z : Vec n, ‖(fderiv ℝ (fderiv ℝ (heatKernel 1)) z a) b‖ * ‖z‖ ^ 2 ∂volume) := by
  let H (s : ℝ) (z : Vec n) : ℝ := (fderiv ℝ (fderiv ℝ (heatKernel s)) z a) b
  let K (z : Vec n) : ℝ := ‖H t z‖ * ‖z‖ ^ 2
  let A : ℝ := (B : ℝ) / δ ^ 2
  let d : ℝ := Real.sqrt t
  let c : ℝ := d⁻¹ ^ n * t⁻¹
  let D : ℝ := ‖(∫ u : Vec n, heatGaussian u)⁻¹‖ * (‖a‖ * ‖b‖) * 72
  have hd : 0 < d := Real.sqrt_pos.2 ht
  have hscale (z : Vec n) : H t z = c * H 1 (d⁻¹ • z) :=
    fderiv_fderiv_heatKernel_eq_scaled_unit ht z a b
  have hH₁ : Continuous (H 1) := by
    have hprofile : H 1 = fun z =>
        (∫ u : Vec n, heatGaussian u)⁻¹ *
          ((⟪z, b⟫ * ⟪z, a⟫ / 4 - ⟪b, a⟫ / 2) * heatGaussian z) :=
      funext fun z => separatedFlux_unitHessian_formula z a b
    rw [hprofile]
    unfold heatGaussian
    fun_prop
  have hH : Continuous (H t) := by
    rw [show H t = (fun z : Vec n => c * H 1 (d⁻¹ • z)) from funext hscale]
    have hdil : Continuous (fun z : Vec n => d⁻¹ • z) := continuous_id.const_smul d⁻¹
    exact continuous_const.mul (hH₁.comp hdil)
  have hKcont : Continuous K := hH.norm.mul (continuous_norm.pow 2)
  have hK₀ (z : Vec n) : 0 ≤ K z := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hGaussian (r : ℝ) (hr : 0 < r) :
      Integrable (fun z : Vec n => heatGaussian (r⁻¹ • z)) volume := by
    have hmass :
        (∫ z : Vec n, heatGaussian (r⁻¹ • z)) =
          r ^ Module.finrank ℝ (Vec n) * (∫ z : Vec n, heatGaussian z) := by
      simpa only [smul_eq_mul] using
        Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Vec n))
          (heatGaussian (N := n)) hr.le
    by_contra h
    rw [integral_undef h] at hmass
    exact (mul_pos (pow_pos hr _) (heatGaussian_integral_pos (N := n))).ne' hmass.symm
  have hEnv : Integrable (fun z : Vec n =>
      heatGaussian ((Real.sqrt 2)⁻¹ • (d⁻¹ • z))) volume := by
    simpa only [smul_smul, mul_inv_rev] using
      hGaussian (d * Real.sqrt 2) (mul_pos hd (Real.sqrt_pos.2 (by norm_num)))
  have hweight (z : Vec n) : ‖z‖ ^ 2 = t * ‖d⁻¹ • z‖ ^ 2 := by
    have hd₂ : d ^ 2 = t := Real.sq_sqrt ht.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), mul_pow, inv_pow,
      hd₂, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hK : Integrable K volume := by
    refine Integrable.mono' (hEnv.const_mul ((‖c‖ * t) * D))
      hKcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hK₀ z)]
    calc
      K z = (‖c‖ * t) * (‖H 1 (d⁻¹ • z)‖ * ‖d⁻¹ • z‖ ^ 2) := by
        change ‖H t z‖ * ‖z‖ ^ 2 = _
        rw [hscale, norm_mul, hweight]
        ring
      _ ≤ (‖c‖ * t) * (D * heatGaussian ((Real.sqrt 2)⁻¹ • (d⁻¹ • z))) :=
        mul_le_mul_of_nonneg_left (separatedFlux_unitHessian_weight_two_le _ a b)
          (mul_nonneg (norm_nonneg _) ht.le)
      _ = _ := by simp only [mul_assoc]
  have hreflect := integrable_reflected_scalarKernel_and_integral_norm
    (volume : Measure (Vec n)) x K hK
  have hKn (z : Vec n) : ‖K z‖ = K z := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hK₀ z)]
  have htransport : (∫ y : Vec n, K (x - y) ∂volume) = ∫ z : Vec n, K z ∂volume := by
    simpa only [hKn] using hreflect.2
  have htime : (∫ z : Vec n, K z ∂volume) =
      ∫ z : Vec n, ‖H 1 z‖ * ‖z‖ ^ 2 ∂volume := by
    have htwo : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
    have hexp : (2 : ℝ) / 2 - 1 = 0 := by norm_num
    simpa only [K, H, htwo, Real.rpow_two, hexp, Real.rpow_zero, one_mul] using
      integral_norm_heatKernel_hessian_mul_rpow_eq_scaled_unit ht (2 : ℝ≥0) a b
  have hA : 0 ≤ A := div_nonneg B.coe_nonneg (sq_nonneg δ)
  have hball : MeasurableSet {y : Vec n | ‖x - y‖ < δ} :=
    (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const).measurableSet
  have hzero' : ∀ᵐ y : Vec n ∂volume, ‖x - y‖ < δ → F y = 0 :=
    (ae_restrict_iff' hball).1 hzero
  let G (y : Vec n) : Vec m := H t (x - y) • F y
  have hGmeas : AEStronglyMeasurable G volume :=
    (hH.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hF
  have hbound : ∀ᵐ y : Vec n ∂volume, ‖G y‖ ≤ A * K (x - y) := by
    filter_upwards [hB, hzero'] with y hy hzy
    change ‖H t (x - y) • F y‖ ≤ A * K (x - y)
    by_cases hnear : ‖x - y‖ < δ
    · rw [hzy hnear, smul_zero, norm_zero]
      exact mul_nonneg hA (hK₀ _)
    · have hdist : δ ^ 2 ≤ ‖x - y‖ ^ 2 :=
        pow_le_pow_left₀ hδ.le (le_of_not_gt hnear) 2
      have hBdist : (B : ℝ) ≤ A * ‖x - y‖ ^ 2 := by
        calc
          (B : ℝ) = A * δ ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hδ.ne')).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hdist hA
      rw [norm_smul]
      calc
        ‖H t (x - y)‖ * ‖F y‖ ≤ ‖H t (x - y)‖ * (B : ℝ) :=
          mul_le_mul_of_nonneg_left hy (norm_nonneg _)
        _ ≤ ‖H t (x - y)‖ * (A * ‖x - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hBdist (norm_nonneg _)
        _ = _ := by dsimp only [K]; ring
  have hmajor : Integrable (fun y : Vec n => A * K (x - y)) volume :=
    hreflect.1.const_mul A
  have hG : Integrable G volume := Integrable.mono' hmajor hGmeas hbound
  change Integrable G volume ∧
    ‖∫ y : Vec n, G y ∂volume‖ ≤ A * (∫ z : Vec n, ‖H 1 z‖ * ‖z‖ ^ 2 ∂volume)
  refine ⟨hG, ?_⟩
  calc
    ‖∫ y : Vec n, G y ∂volume‖ ≤ ∫ y : Vec n, ‖G y‖ ∂volume :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y : Vec n, A * K (x - y) ∂volume :=
      integral_mono_ae hG.norm hmajor hbound
    _ = _ := by rw [integral_const_mul, htransport, htime]

end Schauder
