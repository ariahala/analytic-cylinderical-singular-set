import Schauder.PDE.Heat.Convolution.HeatGradientSourceSegmentIntegral
import Schauder.PDE.Heat.Convolution.HeatScalarSourceSegmentProductIntegrability
import Schauder.PDE.Heat.ScalarCutoff.HeatCutoffSourceFixedTimeGradient
import Schauder.PDE.Heat.Convolution.HeatSourceConvolutionBound

namespace Schauder

open MeasureTheory
open scoped ENNReal NNReal Interval

/-- At positive time, the value convolution increment of a bounded scalar-kernel
source is the segment integral of its directional gradient convolution. -/
theorem integral_heatKernel_scalarSource_sub_eq_gradient_segment
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {t : ℝ} (ht : 0 < t) (a b : EuclideanSpace ℝ (Fin n))
    (M : ℝ≥0) (S : EuclideanSpace ℝ (Fin n) → E)
    (hS : AEStronglyMeasurable S volume)
    (hM : ∀ᵐ y ∂volume, ‖S y‖ ≤ (M : ℝ)) :
    (∫ y, heatKernel t (b - y) • S y) - (∫ y, heatKernel t (a - y) • S y) =
      ∫ s in (0 : ℝ)..1, ∫ y,
        fderiv ℝ (heatKernel t) (a + s • (b - a) - y) (b - a) • S y := by
  classical
  by_cases hn : n = 0
  · subst n
    have hba : b = a := by
      ext i
      exact Fin.elim0 i
    subst b
    simp
  letI : NeZero n := ⟨hn⟩
  let ν := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  letI : IsFiniteMeasure ν := ⟨by
    change ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) Set.univ < ∞
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let d : Vec n := b - a
  let H (w : Vec n) : ℝ := fderiv ℝ (heatKernel t) w d
  let φ (p : ℝ × Vec n) : Vec n := a + p.1 • d - p.2
  let F (s : ℝ) (y : Vec n) : E := H (φ (s, y)) • S y
  have hK : ContDiff ℝ 1 (heatKernel t : Vec n → ℝ) := by
    have hsq : ContDiff ℝ 1 (fun w : Vec n => ‖w‖ ^ 2) := contDiff_id.norm_sq ℝ
    have harg : ContDiff ℝ 1 (fun w : Vec n => -(‖w‖ ^ 2) / 4) := by
      simp only [div_eq_mul_inv]
      exact hsq.neg.mul contDiff_const
    have hGaussian : ContDiff ℝ 1 (heatGaussian : Vec n → ℝ) :=
      Real.contDiff_exp.comp harg
    have hscale : ContDiff ℝ 1 (fun w : Vec n => (Real.sqrt t)⁻¹ • w) := by
      have hc : ContDiff ℝ 1 (fun _ : Vec n => (Real.sqrt t)⁻¹) := contDiff_const
      have hid : ContDiff ℝ 1 (id : Vec n → Vec n) := contDiff_id
      exact hc.smul hid
    unfold heatKernel
    exact contDiff_const.mul (hGaussian.comp hscale)
  have hHc : Continuous H :=
    (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- Use the fixed-time gradient lemma with the constant scalar source 1,
  -- then undo its reflection at the origin.
  have hHneg : Integrable (fun y : Vec n => H (0 - y)) := by
    have hOne : AEStronglyMeasurable (fun _ : Vec n => (1 : ℝ)) volume :=
      stronglyMeasurable_const.aestronglyMeasurable
    have hOneBound : ∀ᵐ y : Vec n ∂volume, ‖(fun _ : Vec n => (1 : ℝ)) y‖ ≤ 1 :=
      Filter.Eventually.of_forall fun _ => by simp only [norm_one, le_refl]
    simpa only [H, smul_eq_mul, mul_one] using
      (integrable_and_norm_heatGradient_cutoffSource_fixedTime
        hOne hOneBound zero_le_one ht (0 : Vec n) d).1
  have hH : Integrable H := by
    obtain ⟨hI, _⟩ := integrable_reflected_scalarKernel_and_integral_norm
      (volume : Measure (Vec n)) 0 (fun y => H (0 - y)) hHneg
    simpa only [zero_sub, neg_neg] using hI
  have hvalue (x : Vec n) : Integrable (fun y => heatKernel t (x - y) • S y) := by
    obtain ⟨hI, _⟩ := integrable_reflected_scalarKernel_and_integral_norm
      (volume : Measure (Vec n)) x (heatKernel t) (heatKernel_integrable ht)
    exact (integrable_and_norm_integral_smul_le_of_ae_bound hI hS hM).1
  have hφ : Continuous φ :=
    (continuous_const.add (continuous_fst.smul continuous_const)).sub continuous_snd
  let G (p : ℝ × Vec n) : ℝ := (M : ℝ) * |H (φ p)|
  have hGc : Continuous G := continuous_const.mul (hHc.comp hφ).abs
  have hGnorm (p : ℝ × Vec n) : ‖G p‖ = (M : ℝ) * |H (φ p)| :=
    Real.norm_of_nonneg (mul_nonneg M.coe_nonneg (abs_nonneg _))
  have hslice (s : ℝ) :
      Integrable (fun y : Vec n => G (s, y)) ∧
        (∫ y : Vec n, ‖G (s, y)‖) = (M : ℝ) * (∫ w : Vec n, ‖H w‖) := by
    obtain ⟨hI, hnorm⟩ := integrable_reflected_scalarKernel_and_integral_norm
      (volume : Measure (Vec n)) (a + s • d) H hH
    refine ⟨?_, ?_⟩
    · simpa only [G, φ, Real.norm_eq_abs] using hI.norm.const_mul (M : ℝ)
    · simp_rw [hGnorm, φ, ← Real.norm_eq_abs]
      rw [integral_const_mul, hnorm]
  have hG : Integrable G (ν.prod (volume : Measure (Vec n))) := by
    apply (integrable_prod_iff hGc.stronglyMeasurable.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall fun s => (hslice s).1, ?_⟩
    rw [show (fun s : ℝ => ∫ y : Vec n, ‖G (s, y)‖) =
      (fun _ : ℝ => (M : ℝ) * (∫ w : Vec n, ‖H w‖)) from
      funext fun s => (hslice s).2]
    exact integrable_const _
  -- Lift spatial a.e. statements through the second projection using a
  -- measurable null superset of the exceptional set.
  have hlift (P : Vec n → Prop) (hP : ∀ᵐ y ∂(volume : Measure (Vec n)), P y) :
      ∀ᵐ p ∂ν.prod (volume : Measure (Vec n)), P p.2 := by
    let N := toMeasurable (volume : Measure (Vec n)) {y | ¬ P y}
    have hNzero : (volume : Measure (Vec n)) N = 0 := by
      change (volume : Measure (Vec n))
        (toMeasurable (volume : Measure (Vec n)) {y | ¬ P y}) = 0
      rw [measure_toMeasurable]
      exact ae_iff.mp hP
    have hprod : ∀ᵐ p ∂ν.prod (volume : Measure (Vec n)), p.2 ∉ N := by
      rw [ae_iff]
      have hbad : {p : ℝ × Vec n | ¬ (p.2 ∉ N)} = (Set.univ : Set ℝ) ×ˢ N := by
        ext p
        simp
      rw [hbad, Measure.prod_prod, hNzero, mul_zero]
    filter_upwards [hprod] with p hp
    by_contra hnP
    exact hp (subset_toMeasurable (volume : Measure (Vec n)) {y | ¬ P y} hnP)
  let S₀ := hS.mk S
  have hS₀ : StronglyMeasurable S₀ := hS.stronglyMeasurable_mk
  have hSeq : ∀ᵐ p ∂ν.prod (volume : Measure (Vec n)), S p.2 = S₀ p.2 :=
    hlift (fun y => S y = S₀ y) hS.ae_eq_mk
  have hSbound : ∀ᵐ p ∂ν.prod (volume : Measure (Vec n)), ‖S p.2‖ ≤ (M : ℝ) :=
    hlift (fun y => ‖S y‖ ≤ (M : ℝ)) hM
  have hF₀ : StronglyMeasurable (fun p : ℝ × Vec n => H (φ p) • S₀ p.2) :=
    (hHc.comp hφ).stronglyMeasurable.smul (hS₀.comp_measurable measurable_snd)
  have hFm : AEStronglyMeasurable (fun p : ℝ × Vec n => F p.1 p.2)
      (ν.prod volume) := by
    refine hF₀.aestronglyMeasurable.congr ?_
    filter_upwards [hSeq] with p hp
    change H (φ p) • S₀ p.2 = H (φ p) • S p.2
    rw [hp]
  have hF : Integrable (fun p : ℝ × Vec n => F p.1 p.2) (ν.prod volume) := by
    refine hG.mono hFm ?_
    filter_upwards [hSbound] with p hp
    change ‖H (φ p) • S p.2‖ ≤ ‖G p‖
    rw [norm_smul, Real.norm_eq_abs, hGnorm, mul_comm (M : ℝ)]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  change (∫ y, heatKernel t (b - y) • S y) - (∫ y, heatKernel t (a - y) • S y) =
    ∫ s in (0 : ℝ)..1, ∫ y, F s y
  calc
    _ = ∫ y : Vec n, (∫ s in (0 : ℝ)..1, H (φ (s, y))) • S y :=
      integral_scalarSource_convolution_sub_eq_lineFTC
        (volume : Measure (Vec n)) (heatKernel t) S a b hK (hvalue a) (hvalue b)
    _ = ∫ y : Vec n, ∫ s, F s y ∂ν := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      let k (s : ℝ) : ℝ := H (φ (s, y))
      have hk : Continuous k := hHc.comp (hφ.comp (continuous_id.prodMk continuous_const))
      have hkI : Integrable k ν := (hk.intervalIntegrable 0 1).1
      change (∫ s in (0 : ℝ)..1, k s) • S y = ∫ s, k s • S y ∂ν
      rw [intervalIntegral.integral_of_le h01]
      let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (S y)
      change L (∫ s, k s ∂ν) = ∫ s, L (k s) ∂ν
      exact (L.integral_comp_comm hkI).symm
    _ = ∫ s, (∫ y : Vec n, F s y) ∂ν :=
      (integral_integral_swap (f := F) hF).symm
    _ = _ := (intervalIntegral.integral_of_le h01).symm

end Schauder
