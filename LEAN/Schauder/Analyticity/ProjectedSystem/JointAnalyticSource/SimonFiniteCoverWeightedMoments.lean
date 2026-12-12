import Schauder.Analyticity.ProjectedSystem.AreaVariation.ChartWeightedAreaCovectorSobolev
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Real weighted moments of angular Sobolev chart arrays -/

namespace Schauder.Analyticity

open BesselPotentialSpace MeasureTheory
open scoped BesselPotentialSpace

noncomputable section

variable {E I M : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Fintype I] {s : ℝ}

/-- Pair the angular field on each chart with the fixed weight for each test
coordinate, then sum the chart contributions. The resulting real map is
bounded for a finite set of test coordinates. -/
def finiteCoverSobolevMomentL (hs : Module.finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (μ : I → Measure E) (w : M → I → E → ℝ) (hw : ∀ a i, Integrable (w a i) (μ i)) :
    (I → H^{s}(E)) →L[ℝ] (M → ℝ) :=
  ContinuousLinearMap.pi fun a => ∑ i,
    Complex.reCLM.comp (((chartBesselWeightedIntegralL hs h₀ (μ i)
      (Complex.ofRealCLM ∘ w a i) (Complex.ofRealCLM.integrable_comp (hw a i))).restrictScalars ℝ).comp
      (ContinuousLinearMap.proj i))

/-- If the real part of each continuous representative agrees almost
everywhere with the physical chart field, the Sobolev moments are the sums
of the real weighted angular integrals. -/
theorem finiteCoverSobolevMomentL_eq_sum_integral
    (hs : Module.finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (μ : I → Measure E) (w : M → I → E → ℝ) (hw : ∀ a i, Integrable (w a i) (μ i))
    (u : I → H^{s}(E)) (f : I → E → ℝ)
    (hf : ∀ i, ∀ᵐ x ∂μ i, (chartBesselPointEvalL hs h₀ x (u i)).re = f i x) (a : M) :
    finiteCoverSobolevMomentL hs h₀ μ w hw u a = ∑ i, ∫ x, w a i x * f i x ∂μ i := by
  simp only [finiteCoverSobolevMomentL, ContinuousLinearMap.pi_apply,
    sum_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.proj_apply,
    chartBesselWeightedIntegralL_apply, Function.comp_apply, Complex.ofRealCLM_apply]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨C, _, hC⟩ := exists_norm_chartBesselPointEvalL_le hs h₀
  have hwC : Integrable (fun x => (w a i x : ℂ)) (μ i) := by
    simpa only [Function.comp_apply, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integrable_comp (hw a i)
  have hInt : Integrable (fun x => (w a i x : ℂ) * chartBesselPointEvalL hs h₀ x (u i))
      (μ i) := hwC.mul_bdd (chartBesselContinuousRep hs h₀ (u i)).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x =>
          ((chartBesselPointEvalL hs h₀ x).le_opNorm (u i)).trans
            (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)))
  change Complex.reCLM (∫ x, (w a i x : ℂ) * chartBesselPointEvalL hs h₀ x (u i) ∂μ i) = _
  rw [← Complex.reCLM.integral_comp_comm hInt]
  apply integral_congr_ae
  filter_upwards [hf i] with x hx
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hx]

end
end Schauder.Analyticity
