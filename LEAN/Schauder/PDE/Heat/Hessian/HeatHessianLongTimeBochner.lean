import Schauder.PDE.Heat.Hessian.HeatHessianLongTimeUpperIntegral
import Schauder.PDE.Heat.Hessian.HeatHessianSegmentIntegral
import Schauder.PDE.Heat.Kernel.HeatKernelHessianScaling
import Schauder.PDE.Heat.Kernel.HeatScaleIntegral
import Mathlib.MeasureTheory.Integral.Prod

namespace Schauder

open Filter MeasureTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

private theorem contDiff_unitHeatHessian_apply {N : ℕ} (p q : Vec N) :
    ContDiff ℝ 1 (fun y : Vec N =>
      (fderiv ℝ (fderiv ℝ (heatKernel 1)) y p) q) := by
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
  have hunit : ContDiff ℝ 3 (heatKernel 1 : Vec N → ℝ) := by
    rw [hunit_eq]
    exact contDiff_const.mul hgaussian
  have hfirst : ContDiff ℝ 2 (fderiv ℝ (heatKernel 1 : Vec N → ℝ)) :=
    hunit.fderiv_right (by norm_num)
  have hsecond : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (heatKernel 1 : Vec N → ℝ))) :=
    hfirst.fderiv_right (by norm_num)
  exact (hsecond.clm_apply contDiff_const).clm_apply contDiff_const

/-- The endpoint heat Hessian increment is Bochner integrable on the long-time
interval, with the coefficient of the long-time upper-integral estimate. -/
theorem integrableOn_heatHessian_endpoint_increment_of_longTime_upperIntegral
    {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1)
    (K : ℝ≥0) (A : Vec N → F) (hA_bdd : ∃ B : ℝ, ∀ z, ‖A z‖ ≤ B)
    (hA : HolderWith K α A) (x x' p q : Vec N)
    {T : ℝ} (hδ : 0 < dist x' x) (hT : dist x' x ^ (2 : ℕ) ≤ T) :
    let δ := dist x' x
    let a : ℝ := α
    let S : Set ℝ := Ioc (δ ^ (2 : ℕ)) T
    let H (t : ℝ) (y : Vec N) : ℝ :=
      (fderiv ℝ (fderiv ℝ (heatKernel t)) y p) q
    let J (t : ℝ) : F := ∫ z : Vec N, (H t (x' - z) - H t (x - z)) • A z
    let u : Vec N := δ⁻¹ • (x' - x)
    let v : Vec N := ‖p‖⁻¹ • p
    let w : Vec N := ‖q‖⁻¹ • q
    let U : ℝ := ∫ z : Vec N,
      ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z u) v) w‖ * ‖z‖ ^ a
    let M : ℝ := (K : ℝ) * ‖p‖ * ‖q‖ * U
    let L := ENNReal.ofReal (M * (2 / (1 - a)) * δ ^ a)
    IntegrableOn J S ∧ (∫ t in S, ‖J t‖) ≤ L.toReal := by
  intro δ a S H J u v w U M L
  let b : ℝ := δ ^ (2 : ℕ)
  have hb : 0 < b := pow_pos hδ _
  have hS : MeasurableSet S := measurableSet_Ioc
  have htime {t : ℝ} (ht : t ∈ S) : 0 < t := hb.trans ht.1
  have hunit : ContDiff ℝ 1 (H 1) := contDiff_unitHeatHessian_apply p q
  have hscale (t : ℝ) (ht : 0 < t) (y : Vec N) :
      H t y = (((Real.sqrt t)⁻¹) ^ N * t⁻¹) * H 1 ((Real.sqrt t)⁻¹ • y) :=
    fderiv_fderiv_heatKernel_eq_scaled_unit ht y p q

  -- Clipping time makes the scaled formula continuous on all of the product space.
  let τ (t : ℝ) : ℝ := max t b
  have hτ : Continuous τ := continuous_id.max continuous_const
  have hτpos (t : ℝ) : 0 < τ t := hb.trans_le (le_max_right t b)
  let ρ (t : ℝ) : ℝ := (Real.sqrt (τ t))⁻¹
  have hρ : Continuous ρ :=
    (Real.continuous_sqrt.comp hτ).inv₀ fun t => (Real.sqrt_pos.2 (hτpos t)).ne'
  have hfactor : Continuous (fun t : ℝ => ρ t ^ N * (τ t)⁻¹) :=
    (hρ.pow N).mul (hτ.inv₀ fun t => (hτpos t).ne')
  have hendpoint (y : Vec N) :
      Continuous (fun r : ℝ × Vec N => H (τ r.1) (y - r.2)) := by
    have heq : (fun r : ℝ × Vec N => H (τ r.1) (y - r.2)) =
        fun r => (ρ r.1 ^ N * (τ r.1)⁻¹) * H 1 (ρ r.1 • (y - r.2)) :=
      funext fun r => hscale (τ r.1) (hτpos r.1) (y - r.2)
    rw [heq]
    exact (hfactor.comp continuous_fst).mul
      (hunit.continuous.comp
        ((hρ.comp continuous_fst).smul (continuous_const.sub continuous_snd)))
  let G (r : ℝ × Vec N) : F :=
    (H (τ r.1) (x' - r.2) - H (τ r.1) (x - r.2)) • A r.2
  have hG : Continuous G :=
    ((hendpoint x').sub (hendpoint x)).smul ((hA.continuous hα).comp continuous_snd)
  have hclip : StronglyMeasurable (fun t : ℝ => ∫ z : Vec N, G (t, z)) :=
    hG.stronglyMeasurable.integral_prod_right'
  have hJmeas : AEStronglyMeasurable J (volume.restrict S) := by
    refine hclip.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hS] with t ht
    have hτeq : τ t = t := max_eq_left ht.1.le
    change (∫ z : Vec N, G (t, z)) = J t
    simp only [G, J, hτeq]

  let P (z : Vec N) : ℝ →L[ℝ] F :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (A z)
  let Jseg (t : ℝ) : F := ∫ z : Vec N, (∫ s in (0 : ℝ)..1,
    P z (fderiv ℝ (H t) (x + s • (x' - x) - z) (x' - x)))
  have hsegment (t : ℝ) (ht : t ∈ S) : J t = Jseg t := by
    have hHt : ContDiff ℝ 1 (H t) := by
      rw [show H t = fun y =>
        (((Real.sqrt t)⁻¹) ^ N * t⁻¹) * H 1 ((Real.sqrt t)⁻¹ • y) from
        funext (hscale t (htime ht))]
      have hdilation :
          ContDiff ℝ 1 (fun y : Vec N => (Real.sqrt t)⁻¹ • y) := by
        change ContDiff ℝ 1 ((fun _ : Vec N => (Real.sqrt t)⁻¹) • (id : Vec N → Vec N))
        exact contDiff_const.smul contDiff_id
      exact contDiff_const.mul (hunit.comp hdilation)
    simpa only [J, Jseg, P, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply] using
      (integral_convolution_sub_eq_segment_integral
        (μ := (volume : Measure (Vec N))) (H t) hHt P x' x)
  have hupper : (∫⁻ t in S, ENNReal.ofReal ‖J t‖) ≤ L :=
    lintegral_heatHessian_segment_increment_le_longTime α hα hα₁ K A hA_bdd
      hA x x' p q hδ hT
  have htransfer :
      (∫⁻ t in S, ENNReal.ofReal ‖J t‖) = ∫⁻ t in S, ENNReal.ofReal ‖Jseg t‖ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hS] with t ht
    rw [hsegment t ht]
  -- The compiled estimate writes the segment increment in its endpoint form.
  have hseg_upper : (∫⁻ t in S, ENNReal.ofReal ‖Jseg t‖) ≤ L :=
    htransfer ▸ hupper
  have hL : L < ∞ := ENNReal.ofReal_lt_top
  have hJfin : HasFiniteIntegral J (volume.restrict S) := by
    rw [hasFiniteIntegral_def]
    calc
      (∫⁻ t in S, ‖J t‖ₑ) = ∫⁻ t in S, ENNReal.ofReal ‖J t‖ := by
        apply lintegral_congr_ae
        refine Eventually.of_forall fun t => ?_
        change (↑‖J t‖₊ : ℝ≥0∞) = ↑(Real.toNNReal ‖J t‖)
        exact congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (Subtype.ext (by
          change ‖J t‖ = (Real.toNNReal ‖J t‖ : ℝ)
          simp [Real.coe_toNNReal, norm_nonneg]))
      _ = ∫⁻ t in S, ENNReal.ofReal ‖Jseg t‖ := htransfer
      _ < ∞ := hseg_upper.trans_lt hL
  have hJ : IntegrableOn J S := ⟨hJmeas, hJfin⟩
  refine ⟨hJ, ?_⟩
  have hJn : 0 ≤ᵐ[volume.restrict S] fun t => ‖J t‖ :=
    Eventually.of_forall fun t => norm_nonneg (J t)
  have hreal : ENNReal.ofReal (∫ t in S, ‖J t‖) ≤ L := by
    rw [ofReal_integral_eq_lintegral_ofReal hJ.norm hJn, htransfer]
    exact hseg_upper
  have hnonneg : 0 ≤ ∫ t in S, ‖J t‖ := integral_nonneg fun t => norm_nonneg (J t)
  simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono hL.ne hreal

end Schauder
