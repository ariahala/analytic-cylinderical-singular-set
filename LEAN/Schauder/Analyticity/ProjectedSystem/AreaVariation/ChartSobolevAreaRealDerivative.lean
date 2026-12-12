import Schauder.Analyticity.Foundations.SharedAnalysis.ChartBesselPointwiseEvaluation

/-! # Exact real derivatives of chart Sobolev representatives -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Module Set
open scoped BesselPotentialSpace ENNReal Topology

variable {E P : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P] {s : ℝ}

/-- A real continuous representative of a Sobolev-valued family has the genuine
pointwise derivative given by real evaluation of its Fréchet derivative. -/
theorem hasFDerivAt_real_of_chartBesselContinuousRep (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    {U : Set P} {b : P} (hU : U ∈ 𝓝 b) {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω)
    {F : P → H^{s}(E)} {F' : P →L[ℝ] H^{s}(E)} (hF : HasFDerivAt F F' b) (J : P → E → ℝ)
    (hRep : ∀ a ∈ U, ContinuousOn (J a) Ω ∧
      (inclusionLp h₀ (F a) : E → ℂ) =ᵐ[(volume : Measure E).restrict Ω] fun z => (J a z : ℂ)) :
    HasFDerivAt (fun a => J a x)
      ((Complex.reCLM.comp ((chartBesselPointEvalL hs h₀ x).restrictScalars ℝ)).comp F') b := by
  let eval := Complex.reCLM.comp ((chartBesselPointEvalL hs h₀ x).restrictScalars ℝ)
  have hEq : (fun a => J a x) =ᶠ[𝓝 b] eval ∘ F := by
    filter_upwards [hU] with a ha
    have hPoint := chartBesselPointEvalL_eq_of_ae_eq_on hs h₀ hΩ
      (Complex.continuous_ofReal.comp_continuousOn (hRep a ha).1) (hRep a ha).2 hx
    change J a x = (chartBesselPointEvalL hs h₀ x (F a)).re
    simp only [hPoint, Function.comp_apply, Complex.ofReal_re]
  exact (eval.hasFDerivAt.comp b hF).congr_of_eventuallyEq hEq

end Schauder.Analyticity
