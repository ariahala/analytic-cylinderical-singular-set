module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.Analysis.Normed.Operator.Exponential

/-! Duhamel representation from the bounded past for an exponentially stable evolution. -/

public section

namespace Schauder

open Filter MeasureTheory NormedSpace Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem hasDerivAt_exp_sub_apply {A : E →L[ℝ] E} {w f : ℝ → E}
    {t s : ℝ} (hw : HasDerivAt w (A (w s) + f s) s) :
    HasDerivAt (fun r ↦ exp ((t - r) • A) (w r)) (exp ((t - s) • A) (f s)) s := by
  have hexp : HasDerivAt (fun r ↦ exp ((t - r) • A))
      (-(A * exp ((t - s) • A))) s := by
    simpa [Function.comp_def] using
      (hasDerivAt_exp_smul_const' A (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
  have hc (v : E) : exp ((t - s) • A) (A v) = A (exp ((t - s) • A) v) := by
    rw [← mul_apply_eq_comp,
      ((Commute.refl A).smul_right (t - s)).exp_right.eq.symm,
      mul_apply_eq_comp]
  refine (hexp.clm_apply hw).congr_deriv ?_
  simp only [map_add, neg_apply, mul_apply_eq_comp, hc]
  abel

/-- The logarithmic-time homogeneous term vanishes as the starting time tends to
`-∞`. A bounded continuous forcing on the given half-line is enough for the
Duhamel integral. -/
theorem eq_integral_Iic_exp_sub_apply_of_bounded_past
    (A : E →L[ℝ] E) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ)
    (hdecay : ∀ r ≥ 0, ‖exp (r • A)‖ ≤ K * Real.exp (-δ * r))
    {w f : ℝ → E} {t B F : ℝ} (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hw : ∀ s ≤ t, HasDerivAt w (A (w s) + f s) s)
    (hwb : ∀ s ≤ t, ‖w s‖ ≤ B)
    (hf : ContinuousOn f (Iic t)) (hfb : ∀ s ≤ t, ‖f s‖ ≤ F) :
    w t = ∫ s in Iic t, exp ((t - s) • A) (f s) := by
  have hbound (v : E) {s L : ℝ} (hs : s ≤ t) (hL : 0 ≤ L) (hv : ‖v‖ ≤ L) :
      ‖exp ((t - s) • A) v‖ ≤ (K * L * Real.exp (-δ * t)) * Real.exp (δ * s) := by
    calc
      _ ≤ ‖exp ((t - s) • A)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-δ * (t - s))) * L :=
        mul_le_mul (hdecay _ (sub_nonneg.mpr hs)) hv (norm_nonneg _) (by positivity)
      _ = _ := by rw [show -δ * (t - s) = -δ * t + δ * s by ring, Real.exp_add]; ring
  have hLim : Tendsto (fun s ↦ exp ((t - s) • A) (w s)) atBot (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (h := fun s : ℝ ↦ (K * B * Real.exp (-δ * t)) * Real.exp (δ * s)) tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    · have h := Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atBot hδ tendsto_id : Tendsto (fun s : ℝ ↦ δ * s) atBot atBot)
      simpa only [Function.comp_apply, mul_zero] using h.const_mul (K * B * Real.exp (-δ * t))
    · filter_upwards [Iic_mem_atBot t] with s hs using hbound (w s) hs hB (hwb s hs)
  have hInt : IntegrableOn (fun s ↦ exp ((t - s) • A) (f s)) (Iic t) := by
    have hcExp : Continuous fun s ↦ exp ((t - s) • A) :=
      (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id)
    refine ((integrableOn_exp_mul_Iic hδ t).const_mul (K * F * Real.exp (-δ * t))).mono'
      (hcExp.continuousOn.clm_apply hf |>.aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Iic] with s hs
      using hbound (f s) hs hF (hfb s hs)
  have h := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun s hs ↦ hasDerivAt_exp_sub_apply (t := t) (hw s hs)) hInt hLim
  simpa only [sub_self, zero_smul, exp_zero, one_apply_eq_self, sub_zero] using h.symm

/-- Finite-interval Duhamel representation for the same evolution. -/
theorem eq_exp_sub_apply_add_integral_of_hasDerivAt
    (A : E →L[ℝ] E) {w f : ℝ → E} {a t : ℝ} (hat : a ≤ t)
    (hw : ∀ s ∈ Icc a t, HasDerivAt w (A (w s) + f s) s)
    (hf : ContinuousOn f (Icc a t)) :
    w t = exp ((t - a) • A) (w a) + ∫ s in a..t, exp ((t - s) • A) (f s) := by
  have hcExp : Continuous fun s ↦ exp ((t - s) • A) :=
    (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ exp ((t - s) • A) (w s)) (f' := fun s ↦ exp ((t - s) • A) (f s))
    (by rw [uIcc_of_le hat]; exact fun s hs ↦ hasDerivAt_exp_sub_apply (t := t) (hw s hs))
    ((hcExp.continuousOn.clm_apply hf).intervalIntegrable_of_Icc hat)
  simp only [sub_self, zero_smul, exp_zero, one_apply_eq_self] at h
  rw [h, add_sub_cancel]

end Schauder
