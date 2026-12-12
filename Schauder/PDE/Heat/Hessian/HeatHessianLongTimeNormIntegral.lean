import Schauder.PDE.Heat.Hessian.HeatHessianSegmentIntegral
import Schauder.PDE.Heat.Hessian.HeatHessianLongTimeUpperIntegral
import Schauder.PDE.Heat.Hessian.HeatHessianLongTimeBochner

namespace Schauder

open Filter MeasureTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

/-- The real long-time norm integral of the endpoint heat Hessian increment
is bounded by the normalized unit-time third moment with the long-time
scale coefficient. -/
theorem integral_norm_heatHessian_endpoint_increment_le_longTime
    {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1)
    (K : ℝ≥0) (A : Vec N → F) (hA_bdd : ∃ B : ℝ, ∀ z, ‖A z‖ ≤ B)
    (hA : HolderWith K α A) (x x' p q : Vec N)
    {T : ℝ} (hδ : 0 < dist x' x) (hT : dist x' x ^ (2 : ℕ) ≤ T) :
    let δ := dist x' x
    let a : ℝ := α
    let I : Set ℝ := Ioc (δ ^ (2 : ℕ)) T
    let H (t : ℝ) (y : Vec N) : ℝ :=
      (fderiv ℝ (fderiv ℝ (heatKernel t)) y p) q
    let D (t : ℝ) : F := ∫ z : Vec N, (H t (x' - z) - H t (x - z)) • A z
    let u : Vec N := δ⁻¹ • (x' - x)
    let v : Vec N := ‖p‖⁻¹ • p
    let w : Vec N := ‖q‖⁻¹ • q
    let U : ℝ := ∫ z : Vec N,
      ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z u) v) w‖ * ‖z‖ ^ a
    let M : ℝ := (K : ℝ) * ‖p‖ * ‖q‖ * U
    let C : ℝ := M * (2 / (1 - a)) * δ ^ a
    (∫ t in I, ‖D t‖) ≤ C := by
  intro δ a I H D u v w U M C
  have hD : IntegrableOn D I :=
    (integrableOn_heatHessian_endpoint_increment_of_longTime_upperIntegral
      α hα hα₁ K A hA_bdd hA x x' p q hδ hT).1
  have hupper : (∫⁻ t in I, ENNReal.ofReal ‖D t‖) ≤ ENNReal.ofReal C :=
    lintegral_heatHessian_segment_increment_le_longTime
      α hα hα₁ K A hA_bdd hA x x' p q hδ hT

  have hunit : ContDiff ℝ 1 (H 1) := by
    have hid : ContDiff ℝ 3 (fun y : Vec N => y) := contDiff_id
    have hinner : ContDiff ℝ 3 (fun y : Vec N => ⟪y, y⟫) := ContDiff.inner ℝ hid hid
    have hnorm : ContDiff ℝ 3 (fun y : Vec N => ‖y‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using hinner
    have harg : ContDiff ℝ 3 (fun y : Vec N => -(‖y‖ ^ 2) / 4) := by
      simp only [div_eq_mul_inv]
      exact hnorm.neg.mul contDiff_const
    have hgaussian : ContDiff ℝ 3 (heatGaussian (N := N)) :=
      Real.contDiff_exp.comp harg
    have hunit_eq : (heatKernel 1 : Vec N → ℝ) =
        fun y => (∫ z : Vec N, heatGaussian z)⁻¹ * heatGaussian y := by
      funext y
      simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]
    have hkernel : ContDiff ℝ 3 (heatKernel 1 : Vec N → ℝ) := by
      rw [hunit_eq]
      exact contDiff_const.mul hgaussian
    have hfirst : ContDiff ℝ 2 (fderiv ℝ (heatKernel 1 : Vec N → ℝ)) :=
      hkernel.fderiv_right (by norm_num)
    have hsecond : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (heatKernel 1 : Vec N → ℝ))) :=
      hfirst.fderiv_right (by norm_num)
    exact (hsecond.clm_apply contDiff_const).clm_apply contDiff_const

  let P (z : Vec N) : ℝ →L[ℝ] F :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (A z)
  let Dseg (t : ℝ) : F := ∫ z : Vec N, (∫ s in (0 : ℝ)..1,
    P z (fderiv ℝ (H t) (x + s • (x' - x) - z) (x' - x)))
  have hsegment (t : ℝ) (ht : 0 < t) : D t = Dseg t := by
    have hscale (y : Vec N) :
        H t y = (((Real.sqrt t)⁻¹) ^ N * t⁻¹) * H 1 ((Real.sqrt t)⁻¹ • y) :=
      fderiv_fderiv_heatKernel_eq_scaled_unit ht y p q
    have hHt : ContDiff ℝ 1 (H t) := by
      rw [funext hscale]
      have hdilation :
          ContDiff ℝ 1 (fun y : Vec N => (Real.sqrt t)⁻¹ • y) := by
        change ContDiff ℝ 1 ((fun _ : Vec N => (Real.sqrt t)⁻¹) • (id : Vec N → Vec N))
        exact contDiff_const.smul contDiff_id
      exact contDiff_const.mul (hunit.comp hdilation)
    simpa only [D, Dseg, P, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply] using
      (integral_convolution_sub_eq_segment_integral
        (μ := (volume : Measure (Vec N))) (H t) hHt P x' x)

  have hI : MeasurableSet I := measurableSet_Ioc
  have hb : 0 < δ ^ (2 : ℕ) := pow_pos hδ _
  have htransport :
      (∫⁻ t in I, ENNReal.ofReal ‖D t‖) = ∫⁻ t in I, ENNReal.ofReal ‖Dseg t‖ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hI] with t ht
    rw [hsegment t (hb.trans ht.1)]
  -- The compiled upper bound uses the endpoint form of the segment increment.
  have hseg_upper : (∫⁻ t in I, ENNReal.ofReal ‖Dseg t‖) ≤ ENNReal.ofReal C := by
    rw [← htransport]
    exact hupper

  have ha₁ : a < 1 := by
    change (α : ℝ) < 1
    exact_mod_cast hα₁
  have hU : 0 ≤ U :=
    integral_nonneg fun z =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _)
  have hM : 0 ≤ M :=
    mul_nonneg (mul_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg p)) (norm_nonneg q)) hU
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg hM (div_nonneg (by norm_num) (sub_pos.mpr ha₁).le))
      (Real.rpow_nonneg hδ.le _)
  have hfinite : ENNReal.ofReal C ≠ ∞ := ENNReal.ofReal_lt_top.ne
  have hnonneg : 0 ≤ᵐ[volume.restrict I] fun t => ‖D t‖ :=
    Eventually.of_forall fun t => norm_nonneg (D t)
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hD.norm.aestronglyMeasurable, htransport]
  simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono hfinite hseg_upper

end Schauder
