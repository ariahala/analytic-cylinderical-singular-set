import Schauder.PDE.Heat.Divergence.HeatDivergenceShortTimeIncrement
import Schauder.PDE.Heat.Convolution.ScalarKernelReflectionTransport
import Schauder.PDE.Heat.Convolution.HeatGradientSourceSegmentIntegral
import Schauder.PDE.Heat.Convolution.HeatScalarSourceSegmentMoment

namespace Schauder

open MeasureTheory
open scoped ENNReal NNReal

/-- At positive time, the directional heat Hessian times a bounded scalar-cutoff
source is jointly integrable along a segment, so its integrals can be swapped. -/
theorem integrable_and_integral_swap_scalarSource_directionalHessian_segment
    (d q : ℕ) (t : ℝ) (ht : 0 < t) (a b e : Vec d)
    (Q : Vec d → Vec q) (M : ℝ≥0)
    (hQ : AEStronglyMeasurable Q volume)
    (hM : ∀ᵐ w ∂(volume : Measure (Vec d)), ‖Q w‖ ≤ (M : ℝ)) :
    let ν := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
    let H (z : Vec d) : ℝ :=
      (fderiv ℝ (fderiv ℝ (heatKernel t)) z (b - a)) e
    let F (s : ℝ) (w : Vec d) := H (a + s • (b - a) - w) • Q w
    Integrable (fun p : ℝ × Vec d => F p.1 p.2) (ν.prod volume) ∧
      (∫ s, (∫ w, F s w ∂volume) ∂ν) =
        (∫ w, (∫ s, F s w ∂ν) ∂volume) := by
  classical
  intro ν H F
  letI : IsFiniteMeasure ν := ⟨by
    change ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) Set.univ < ∞
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hH : Integrable H := integrable_heatKernel_directional_hessian ht (b - a) e
  have hGaussian : ContDiff ℝ 2 (heatGaussian : Vec d → ℝ) := by
    have hsq : ContDiff ℝ 2 (fun z : Vec d => ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
    have harg : ContDiff ℝ 2 (fun z : Vec d => -(‖z‖ ^ 2) / 4) := by
      simp only [div_eq_mul_inv]
      exact hsq.neg.mul contDiff_const
    exact Real.contDiff_exp.comp harg
  have hK : ContDiff ℝ 2 (heatKernel t : Vec d → ℝ) := by
    have hscale : ContDiff ℝ 2 (fun z : Vec d => (Real.sqrt t)⁻¹ • z) := by
      have hc : ContDiff ℝ 2 (fun _ : Vec d => (Real.sqrt t)⁻¹) := contDiff_const
      have hid : ContDiff ℝ 2 (id : Vec d → Vec d) := contDiff_id
      exact hc.smul hid
    unfold heatKernel
    exact contDiff_const.mul (hGaussian.comp hscale)
  have hD : ContDiff ℝ 1 (fderiv ℝ (heatKernel t : Vec d → ℝ)) :=
    hK.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ (heatKernel t : Vec d → ℝ))) :=
    (hD.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous
  have hHc : Continuous H :=
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
      ((ContinuousLinearMap.apply ℝ (Vec d →L[ℝ] ℝ) (b - a)).continuous.comp hDD))
  let φ (p : ℝ × Vec d) : Vec d := a + p.1 • (b - a) - p.2
  have hφ : Continuous φ :=
    (continuous_const.add (continuous_fst.smul continuous_const)).sub continuous_snd
  let G (p : ℝ × Vec d) : ℝ := (M : ℝ) * |H (φ p)|
  have hGc : Continuous G := continuous_const.mul (hHc.comp hφ).abs
  have hGnorm (p : ℝ × Vec d) : ‖G p‖ = (M : ℝ) * |H (φ p)| := by
    exact Real.norm_of_nonneg (mul_nonneg M.coe_nonneg (abs_nonneg _))
  have hslice (s : ℝ) :
      Integrable (fun w : Vec d => G (s, w)) ∧
        (∫ w : Vec d, ‖G (s, w)‖) = (M : ℝ) * (∫ z : Vec d, ‖H z‖) := by
    obtain ⟨hI, hnorm⟩ :=
      integrable_reflected_scalarKernel_and_integral_norm
        (volume : Measure (Vec d)) (a + s • (b - a)) H hH
    refine ⟨?_, ?_⟩
    · simpa only [G, φ, Real.norm_eq_abs] using hI.norm.const_mul (M : ℝ)
    · simp_rw [hGnorm, φ, ← Real.norm_eq_abs]
      rw [integral_const_mul, hnorm]
  have hG : Integrable G (ν.prod (volume : Measure (Vec d))) := by
    apply (integrable_prod_iff hGc.stronglyMeasurable.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall fun s => (hslice s).1, ?_⟩
    rw [show (fun s : ℝ => ∫ w : Vec d, ‖G (s, w)‖) =
      (fun _ : ℝ => (M : ℝ) * (∫ z : Vec d, ‖H z‖)) from
      funext fun s => (hslice s).2]
    exact integrable_const _
  -- An AE predicate need not be measurable. Lift it using a measurable null
  -- superset of its exceptional set.
  have hlift (P : Vec d → Prop) (hP : ∀ᵐ w ∂(volume : Measure (Vec d)), P w) :
      ∀ᵐ p ∂ν.prod (volume : Measure (Vec d)), P p.2 := by
    let N := toMeasurable (volume : Measure (Vec d)) {w | ¬ P w}
    have hN : MeasurableSet N := measurableSet_toMeasurable _ _
    have hNzero : (volume : Measure (Vec d)) N = 0 := by
      change (volume : Measure (Vec d))
        (toMeasurable (volume : Measure (Vec d)) {w | ¬ P w}) = 0
      rw [measure_toMeasurable]
      exact ae_iff.mp hP
    have hNae : ∀ᵐ w ∂(volume : Measure (Vec d)), w ∉ N := by
      rw [ae_iff]
      simpa only [not_not, Set.setOf_mem_eq] using hNzero
    have hmeas : MeasurableSet {p : ℝ × Vec d | p.2 ∉ N} :=
      hN.compl.preimage measurable_snd
    have hprod : ∀ᵐ p ∂ν.prod (volume : Measure (Vec d)), p.2 ∉ N := by
      first
      | exact (Measure.ae_prod_iff_ae_ae hmeas).2
          (Filter.Eventually.of_forall fun _ => hNae)
      | rw [ae_iff]
        have hbad : {p : ℝ × Vec d | ¬ (p.2 ∉ N)} =
            (Set.univ : Set ℝ) ×ˢ N := by
          ext p
          simp
        rw [hbad, Measure.prod_prod, hNzero, mul_zero]
    filter_upwards [hprod] with p hp
    by_contra hn
    exact hp (subset_toMeasurable (volume : Measure (Vec d)) {w | ¬ P w} hn)
  let Q₀ := hQ.mk Q
  have hQ₀ : StronglyMeasurable Q₀ := hQ.stronglyMeasurable_mk
  have hQeq : ∀ᵐ p ∂ν.prod (volume : Measure (Vec d)), Q p.2 = Q₀ p.2 :=
    hlift (fun w => Q w = Q₀ w) hQ.ae_eq_mk
  have hQbound : ∀ᵐ p ∂ν.prod (volume : Measure (Vec d)), ‖Q p.2‖ ≤ (M : ℝ) :=
    hlift (fun w => ‖Q w‖ ≤ (M : ℝ)) hM
  have hF₀ : StronglyMeasurable (fun p : ℝ × Vec d => H (φ p) • Q₀ p.2) :=
    (hHc.comp hφ).stronglyMeasurable.smul
      (hQ₀.measurable.comp measurable_snd).stronglyMeasurable
  have hFm : AEStronglyMeasurable (fun p : ℝ × Vec d => F p.1 p.2)
      (ν.prod volume) := by
    refine hF₀.aestronglyMeasurable.congr ?_
    filter_upwards [hQeq] with p hp
    change H (φ p) • Q₀ p.2 = H (φ p) • Q p.2
    rw [hp]
  have hF : Integrable (fun p : ℝ × Vec d => F p.1 p.2) (ν.prod volume) := by
    refine hG.mono hFm ?_
    filter_upwards [hQbound] with p hp
    change ‖H (φ p) • Q p.2‖ ≤ ‖G p‖
    rw [norm_smul, Real.norm_eq_abs, hGnorm, mul_comm (M : ℝ)]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  exact ⟨hF, integral_integral_swap (f := F) hF⟩

end Schauder
