import Schauder.Analyticity.ProjectedSystem.AreaVariation.ChartAreaCovectorSobolev
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.ChartSobolevTaylorEvaluation

/-! # Fixed normalization of a Sobolev chart area covector -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal Topology

variable {E P : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P] {s : ℝ}

/-- The area increment multiplied by a fixed Sobolev normalization field. -/
noncomputable def chartSobolevNormalizedAreaIncrement (hs : finrank ℝ E < 2 * s)
    (a : H^{s}(E)) (F : P → H^{s}(E)) (b : P) : H^{s}(E) :=
  BesselPotentialSpace.mulCLM hs a (F b)

/-- Fixed normalization preserves real analyticity and multiplies the pointwise
area representative by the corresponding fixed chart field. -/
theorem analyticOnNhd_normalizedChartAreaLift (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    {U : Set P} {Ω : Set E} {F : P → H^{s}(E)} (hF : AnalyticOnNhd ℝ F U)
    (a : H^{s}(E)) (κ : E → ℂ) (hκ : ContinuousOn κ Ω)
    (ha : (inclusionLp h₀ a : E → ℂ) =ᵐ[(volume : Measure E).restrict Ω] κ)
    (J : P → E → ℂ) (hRep : ∀ b ∈ U, ContinuousOn (J b) Ω ∧
      (inclusionLp h₀ (F b) : E → ℂ) =ᵐ[(volume : Measure E).restrict Ω] J b) :
    AnalyticOnNhd ℝ (chartSobolevNormalizedAreaIncrement hs a F) U ∧
      ∀ b ∈ U, ContinuousOn (fun x => κ x * J b x) Ω ∧
        (inclusionLp h₀ (chartSobolevNormalizedAreaIncrement hs a F b) : E → ℂ) =ᵐ[
          (volume : Measure E).restrict Ω] (fun x => κ x * J b x) := by
  let M := (BesselPotentialSpace.mulCLM hs a).restrictScalars ℝ
  refine ⟨?_,?_⟩
  · intro b hb
    exact (M.analyticAt (F b)).comp (hF b hb)
  · intro b hb
    refine ⟨hκ.mul (hRep b hb).1,?_⟩
    have hmul : (inclusionLp h₀ (BesselPotentialSpace.mulCLM hs a (F b)) : E → ℂ) =ᵐ[volume]
        (fun x => inclusionLp h₀ a x * inclusionLp h₀ (F b) x) := by
      simpa only [toLp_inclusion] using BesselPotentialSpace.coeFn_toLp_inclusion_mulCLM hs h₀ a (F b)
    filter_upwards [ae_restrict_of_ae hmul, ha, (hRep b hb).2] with x hx hax hFx
    simpa only [chartSobolevNormalizedAreaIncrement, hax, hFx] using hx

/-- After multiplication by a fixed Sobolev field representing the reciprocal
reference density, the chart covector is analytic with a local factorial bound.
Its pointwise evaluation is the original chart covector times that fixed
normalizing factor. -/
theorem exists_analytic_normalizedChartAreaCovector_of_areaLift (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    {b₀ : P} {U : Set P} (hU : IsOpen U) (hb₀ : b₀ ∈ U) {Ω : Set E} (hΩ : IsOpen Ω)
    {F : P → H^{s}(E)} (hF : AnalyticOnNhd ℝ F U)
    (a : H^{s}(E)) (κ : E → ℂ) (hκ : ContinuousOn κ Ω)
    (ha : (inclusionLp h₀ a : E → ℂ) =ᵐ[(volume : Measure E).restrict Ω] κ)
    (J : P → E → ℂ) (hRep : ∀ b ∈ U, ContinuousOn (J b) Ω ∧
      (inclusionLp h₀ (F b) : E → ℂ) =ᵐ[(volume : Measure E).restrict Ω] J b) :
    ∃ r C L : ℝ, 0 < r ∧ 0 < C ∧ 0 < L ∧ ball b₀ r ⊆ U ∧
      AnalyticOnNhd ℝ (fderiv ℝ (chartSobolevNormalizedAreaIncrement hs a F)) (ball b₀ r) ∧
      (∀ b ∈ ball b₀ r, ∀ m : ℕ,
        ‖iteratedFDeriv ℝ m (fderiv ℝ (chartSobolevNormalizedAreaIncrement hs a F)) b‖ ≤
          (m.factorial : ℝ) * (C * L ^ m)) ∧
      ∀ b ∈ ball b₀ r, ∀ x ∈ Ω, ∀ v : P,
        fderiv ℝ (fun y => κ x * J y x) b v =
          chartBesselPointEvalL hs h₀ x (fderiv ℝ (chartSobolevNormalizedAreaIncrement hs a F) b v) ∧
        chartBesselPointEvalL hs h₀ x (fderiv ℝ (chartSobolevNormalizedAreaIncrement hs a F) b v) =
          κ x * fderiv ℝ (fun y => J y x) b v := by
  obtain ⟨hNF,hNRep⟩ := analyticOnNhd_normalizedChartAreaLift hs h₀ hF a κ hκ ha J hRep
  obtain ⟨r,C,L,hr,hC,hL,hsub,hAnalytic,hbound,he⟩ :=
    exists_analytic_chartAreaCovector_of_areaLift hs h₀ hU hb₀ hΩ hNF (fun b x => κ x * J b x) hNRep
  refine ⟨r,C,L,hr,hC,hL,hsub,hAnalytic,hbound,?_⟩
  intro b hb x hx v
  refine ⟨he b hb x hx v,?_⟩
  let M := (BesselPotentialSpace.mulCLM hs a).restrictScalars ℝ
  have hD : fderiv ℝ (chartSobolevNormalizedAreaIncrement hs a F) b v =
      BesselPotentialSpace.mulCLM hs a (fderiv ℝ F b v) := by
    change fderiv ℝ (M ∘ F) b v = _
    rw [M.fderiv_comp_left (hF b (hsub hb)).differentiableAt]
    rfl
  have hPoint := iteratedFDeriv_chartBesselContinuousRep_apply hs h₀ (hU.mem_nhds (hsub hb)) hΩ hx
    1 ((hF b (hsub hb)).contDiffAt : ContDiffAt ℝ (1 : ℕ) F b) hRep (fun _ => v)
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at hPoint
  rw [hD, chartBesselPointEvalL_mulCLM, chartBesselPointEvalL_eq_of_ae_eq_on hs h₀ hΩ hκ ha hx, ← hPoint]

end Schauder.Analyticity
