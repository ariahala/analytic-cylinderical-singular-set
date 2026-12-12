import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxHessianBound
import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxHessianIncrement
import Schauder.PDE.Heat.Kernel.HeatKernelHessianScaling
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Schauder

open Filter MeasureTheory Set intervalIntegral
open scoped NNReal

/-- The time-integrated directional Hessian of a bounded separated flux has
a size bound and a spatial increment bound on the interior ball. -/
theorem integrableOn_and_norm_integral_heatHessian_separatedFlux_unitTime
    {n m : ℕ} {B δ : ℝ} (hB₀ : 0 ≤ B) (hδ : 0 < δ)
    {F : Vec n → Vec m} (hF : AEStronglyMeasurable F volume)
    (hB : ∀ᵐ y ∂volume, ‖F y‖ ≤ B)
    (hzero : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Vec n) (3 / 4 + δ)), F y = 0)
    (x x' p q : Vec n) (hx : x ∈ Metric.ball (0 : Vec n) (3 / 4))
    (hx' : x' ∈ Metric.ball (0 : Vec n) (3 / 4)) :
    let H (b : Vec n) (t : ℝ) : Vec m :=
      ∫ y : Vec n, ((fderiv ℝ (fderiv ℝ (heatKernel t)) (b - y) p) q) • F y
    IntegrableOn (H x) (Ioc (0 : ℝ) 1) ∧
      IntegrableOn (H x') (Ioc (0 : ℝ) 1) ∧
      ‖∫ t in Ioc (0 : ℝ) 1, H x t‖ ≤
        (B / δ ^ 2) *
          (∫ z : Vec n, ‖(fderiv ℝ (fderiv ℝ (heatKernel 1)) z p) q‖ * ‖z‖ ^ 2) ∧
      ‖(∫ t in Ioc (0 : ℝ) 1, H x' t) - (∫ t in Ioc (0 : ℝ) 1, H x t)‖ ≤
        2 * (B / δ ^ 2) *
          (∫ z : Vec n,
            ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z) (x' - x)) p q‖ *
              ‖z‖ ^ 2) := by
  by_cases hn : 1 ≤ n
  swap
  · have hn₀ : n = 0 := by omega
    subst n
    have hp : p = 0 := by
      ext i
      exact Fin.elim0 i
    subst p
    simp
  letI : NeZero n := ⟨by omega⟩
  let Bnn : ℝ≥0 := ⟨B, hB₀⟩
  let H (b : Vec n) (t : ℝ) : Vec m :=
    ∫ y : Vec n, ((fderiv ℝ (fderiv ℝ (heatKernel t)) (b - y) p) q) • F y
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let K (z : Vec n) : ℝ := (fderiv ℝ (fderiv ℝ (heatKernel 1)) z p) q
  let C : ℝ := (B / δ ^ 2) * (∫ z : Vec n, ‖K z‖ * ‖z‖ ^ 2)
  let D : ℝ := (B / δ ^ 2) *
    (∫ z : Vec n,
      ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z) (x' - x)) p q‖ * ‖z‖ ^ 2)
  have hzero₀ : ∀ᵐ y ∂volume,
      y ∈ Metric.ball (0 : Vec n) (3 / 4 + δ) → F y = 0 :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 hzero
  have hsep (b : Vec n) (hb : b ∈ Metric.ball (0 : Vec n) (3 / 4)) :
      ∀ᵐ y ∂volume.restrict {y : Vec n | ‖b - y‖ < δ}, F y = 0 := by
    have hnear : MeasurableSet {y : Vec n | ‖b - y‖ < δ} :=
      (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const).measurableSet
    refine (ae_restrict_iff' hnear).2 ?_
    filter_upwards [hzero₀] with y hy hynear
    apply hy
    have hb' : ‖b‖ < (3 / 4 : ℝ) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hb
    change ‖b - y‖ < δ at hynear
    have htri : ‖y‖ ≤ ‖b‖ + ‖b - y‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le b (b - y)
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [hb', hynear, htri]
  have hsep_segment (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ y ∂volume.restrict {y : Vec n | ‖x + s • (x' - x) - y‖ < δ}, F y = 0 := by
    apply hsep
    have hc : Convex ℝ (Metric.ball (0 : Vec n) (3 / 4)) := convex_ball _ _
    have hmem := hc hx hx' (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have hcenter : x + s • (x' - x) = (1 - s) • x + s • x' := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hcenter]
    exact hmem

  have hK : Continuous K := by
    have hsq : ContDiff ℝ 2 (fun z : Vec n => ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
    have harg : ContDiff ℝ 2 (fun z : Vec n => -(‖z‖ ^ 2) / 4) := by
      simp only [div_eq_mul_inv]
      exact hsq.neg.mul contDiff_const
    have hgaussian : ContDiff ℝ 2 (heatGaussian : Vec n → ℝ) :=
      Real.contDiff_exp.comp harg
    have hunit : ContDiff ℝ 2 (heatKernel 1 : Vec n → ℝ) := by
      rw [show (heatKernel 1 : Vec n → ℝ) =
          (fun z => (∫ u : Vec n, heatGaussian u)⁻¹ * heatGaussian z) by
        funext z
        simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]]
      exact contDiff_const.mul hgaussian
    have h₁ : ContDiff ℝ 1 (fderiv ℝ (heatKernel 1 : Vec n → ℝ)) :=
      hunit.fderiv_right (by norm_num)
    have h₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (heatKernel 1 : Vec n → ℝ))) :=
      h₁.fderiv_right (by norm_num)
    exact (h₂.continuous.clm_apply continuous_const).clm_apply continuous_const
  let A : Vec n → Vec m := hF.mk F
  have hA : StronglyMeasurable A := hF.stronglyMeasurable_mk
  have hFA : F =ᵐ[volume] A := hF.ae_eq_mk
  have hHmeas (b : Vec n) : AEStronglyMeasurable (H b) μ := by
    let a (ty : ℝ × Vec n) : ℝ := (Real.sqrt ty.1)⁻¹
    let G (ty : ℝ × Vec n) : Vec m :=
      (a ty ^ n * ty.1⁻¹ * K (a ty • (b - ty.2))) • A ty.2
    have ha : Measurable a := (Real.continuous_sqrt.measurable.comp measurable_fst).inv
    have hpow : Measurable (fun ty : ℝ × Vec n => a ty ^ n) := ha.pow_const n
    have hcoeff : Measurable (fun ty : ℝ × Vec n =>
        a ty ^ n * ty.1⁻¹ * K (a ty • (b - ty.2))) :=
      (hpow.mul measurable_fst.inv).mul
        (hK.measurable.comp (ha.smul (measurable_const.sub measurable_snd)))
    have hG : StronglyMeasurable G :=
      hcoeff.stronglyMeasurable.smul (hA.comp_measurable measurable_snd)
    refine (hG.integral_prod_right' (ν := (volume : Measure (Vec n)))).aestronglyMeasurable.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hFA] with y hy
    change ((Real.sqrt t)⁻¹ ^ n * t⁻¹ * K ((Real.sqrt t)⁻¹ • (b - y))) • A y =
      ((fderiv ℝ (fderiv ℝ (heatKernel t)) (b - y) p) q) • F y
    simp only [K, fderiv_fderiv_heatKernel_eq_scaled_unit ht.1, hy]

  have hconst (c : ℝ) : Integrable (fun _ : ℝ => c) μ :=
    ((continuous_const : Continuous (fun _ : ℝ => c)).intervalIntegrable 0 1).1
  have hsize (b : Vec n) (hb : b ∈ Metric.ball (0 : Vec n) (3 / 4)) :
      ∀ᵐ t ∂μ, ‖H b t‖ ≤ C := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    exact (integrable_and_norm_heatHessian_separatedFlux_fixedTime ht.1 b p q hδ
      (B := Bnn) hF hB (hsep b hb)).2
  have hi (b : Vec n) (hb : b ∈ Metric.ball (0 : Vec n) (3 / 4)) :
      Integrable (H b) μ :=
    (hconst C).mono' (hHmeas b) (hsize b hb)
  have hrpow : (∫ t : ℝ, t ^ (-(1 / 2 : ℝ)) ∂μ) = 2 := by
    change (∫ t in Ioc (0 : ℝ) 1, t ^ (-(1 / 2 : ℝ))) = 2
    rw [← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    have he : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [he, Real.one_rpow, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    norm_num
  have hrpow_i : Integrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) μ := by
    by_contra h
    rw [integral_undef h] at hrpow
    norm_num at hrpow
  have hinc : ∀ᵐ t ∂μ, ‖H x' t - H x t‖ ≤ D * t ^ (-(1 / 2 : ℝ)) := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    calc
      ‖H x' t - H x t‖ ≤
          (B / δ ^ 2) * t ^ (-(1 / 2 : ℝ)) *
            (∫ z : Vec n,
              ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z) (x' - x)) p q‖ *
                ‖z‖ ^ 2) :=
        norm_heatHessian_separatedFlux_increment_fixedTime hn ht.1 x x' p q hδ
          (B := Bnn) hF hB hsep_segment
      _ = _ := by dsimp only [D]; ring

  change Integrable (H x) μ ∧ Integrable (H x') μ ∧
    ‖∫ t : ℝ, H x t ∂μ‖ ≤ C ∧
    ‖(∫ t : ℝ, H x' t ∂μ) - (∫ t : ℝ, H x t ∂μ)‖ ≤ 2 * (B / δ ^ 2) *
      (∫ z : Vec n,
        ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z) (x' - x)) p q‖ * ‖z‖ ^ 2)
  refine ⟨hi x hx, hi x' hx', ?_, ?_⟩
  · calc
      _ ≤ ∫ t : ℝ, ‖H x t‖ ∂μ := norm_integral_le_integral_norm (H x)
      _ ≤ ∫ _ : ℝ, C ∂μ := integral_mono_ae (hi x hx).norm (hconst C) (hsize x hx)
      _ = C := by
        change (∫ _ in Ioc (0 : ℝ) 1, C) = C
        rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const]
        simp only [sub_zero, one_smul]
  · rw [← integral_sub (hi x' hx') (hi x hx)]
    calc
      _ ≤ ∫ t : ℝ, ‖H x' t - H x t‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, D * t ^ (-(1 / 2 : ℝ)) ∂μ :=
        integral_mono_ae ((hi x' hx').sub (hi x hx)).norm (hrpow_i.const_mul D) hinc
      _ = D * 2 := by rw [MeasureTheory.integral_const_mul, hrpow]
      _ = _ := by dsimp only [D]; ring

end Schauder
