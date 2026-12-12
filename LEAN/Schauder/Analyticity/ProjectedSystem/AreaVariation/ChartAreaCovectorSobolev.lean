import Schauder.Analyticity.Foundations.SharedAnalysis.ChartBesselPointwiseEvaluation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.ChartSobolevRelativeGramDensity
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # The Sobolev first variation of an analytic chart Gram increment -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal Topology

variable {E P ι : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] {s : ℝ}

/-- An analytic lift of the Gram increment gives an analytic Sobolev area increment on a
smaller parameter ball. The pointwise representative is the real square-root difference. -/
theorem exists_analytic_chartAreaIncrement_of_gramLift (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    {U : Set P} {b₀ : P} (hU : U ∈ 𝓝 b₀) {Ω : Set E} (hΩ : IsOpen Ω)
    {G : P → ι → ι → H^{s}(E)} (hG₀ : G b₀ = 0) (hG : AnalyticOnNhd ℝ G U)
    (A : ι → ι → H^{s}(E)) (a : H^{s}(E))
    (A₀ B : E → Matrix ι ι ℂ) (V : P → E → Matrix ι ι ℂ)
    (c : E → ℝ) (d : P → E → ℝ)
    (hA : ∀ᵐ x ∂(volume : Measure E).restrict Ω, ∀ i j, inclusionLp h₀ (A i j) x = A₀ x i j)
    (ha : ∀ᵐ x ∂(volume : Measure E).restrict Ω, inclusionLp h₀ a x = (Real.sqrt (c x) : ℂ))
    (hRep : ∀ b ∈ U, ∀ᵐ x ∂(volume : Measure E).restrict Ω, ∀ i j,
      inclusionLp h₀ (G b i j) x = V b x i j)
    (hModel : ∀ x ∈ Ω, A₀ x * B x = 1 ∧ 0 < c x ∧ (B x).det = (c x : ℂ))
    (hDet : ∀ b ∈ U, ∀ x ∈ Ω, 0 ≤ d b x ∧ (B x + V b x).det = (d b x : ℂ)) :
    ∃ (r : ℝ) (F : P → H^{s}(E)), 0 < r ∧ ball b₀ r ⊆ U ∧ F b₀ = 0 ∧
      AnalyticOnNhd ℝ F (ball b₀ r) ∧
      ∀ b ∈ ball b₀ r, ∀ᵐ x ∂(volume : Measure E).restrict Ω,
        inclusionLp h₀ (F b) x = ((Real.sqrt (d b x) - Real.sqrt (c x) : ℝ) : ℂ) := by
  obtain ⟨δ, _, _, D, hδ, _, _, hD₀, hD, _, hDensity⟩ :=
    exists_chartSobolevRelativeGramDensity_analyticOnNhd hs h₀ A a
  have hB : ball 0 δ ∈ 𝓝 (G b₀) := by rw [hG₀]; exact ball_mem_nhds 0 hδ
  have hNear : G ⁻¹' ball 0 δ ∈ 𝓝 b₀ := (hG b₀ (mem_of_mem_nhds hU)).continuousAt hB
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hNear)
  let F : P → H^{s}(E) := D ∘ G
  refine ⟨r, F, hr, fun _ hb => (hR hb).1, by simp only [F, Function.comp_apply, hG₀, hD₀], ?_, ?_⟩
  · intro b hb
    exact (hD (G b) (hR hb).2).restrictScalars.comp (hG b (hR hb).1)
  · intro b hb
    filter_upwards [ae_restrict_of_ae (hDensity (G b) (hR hb).2), hA, ha, hRep b (hR hb).1,
      ae_restrict_mem hΩ.measurableSet] with x hFormula hxA hxa hxV hxΩ
    have hMatrixA : Matrix.of (fun i j => inclusionLp h₀ (A i j) x) = A₀ x := Matrix.ext hxA
    have hMatrixV : Matrix.of (fun i j => inclusionLp h₀ (G b i j) x) = V b x := Matrix.ext hxV
    obtain ⟨hInv, hPos, hc⟩ := hModel x hxΩ
    obtain ⟨hNonneg, hd⟩ := hDet b (hR hb).1 x hxΩ
    change inclusionLp h₀ (D (G b)) x = _
    rw [hFormula, hxa, hMatrixA, hMatrixV]
    exact relativeGramDensity_eq_sqrt_sub_sqrt _ _ _ hInv hPos hNonneg hc hd

/-- An analytic Sobolev chart area lift gives an analytic derivative field, with a
uniform factorial bound and the exact pointwise first variation throughout the chart. -/
theorem exists_analytic_chartAreaCovector_of_areaLift (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    {b₀ : P} {U : Set P} (hU : IsOpen U) (hb₀ : b₀ ∈ U) {Ω : Set E} (hΩ : IsOpen Ω)
    {F : P → H^{s}(E)} (hF : AnalyticOnNhd ℝ F U) (J : P → E → ℂ)
    (hRep : ∀ b ∈ U, ContinuousOn (J b) Ω ∧
      (inclusionLp h₀ (F b) : E → ℂ) =ᵐ[(volume : Measure E).restrict Ω] J b) :
    ∃ r C L : ℝ, 0 < r ∧ 0 < C ∧ 0 < L ∧ ball b₀ r ⊆ U ∧
      AnalyticOnNhd ℝ (fderiv ℝ F) (ball b₀ r) ∧
      (∀ b ∈ ball b₀ r, ∀ m : ℕ,
        ‖iteratedFDeriv ℝ m (fderiv ℝ F) b‖ ≤ (m.factorial : ℝ) * (C * L ^ m)) ∧
      ∀ b ∈ ball b₀ r, ∀ x ∈ Ω, ∀ v : P,
        fderiv ℝ (fun y => J y x) b v = chartBesselPointEvalL hs h₀ x (fderiv ℝ F b v) := by
  have hD : AnalyticOnNhd ℝ (fderiv ℝ F) U := hF.fderiv
  obtain ⟨r,C,L,hr,hC,hL,hDiff⟩ := exists_norm_iteratedFDeriv_le_factorial_of_analyticAt (hD b₀ hb₀)
  obtain ⟨t,ht,hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hb₀)
  have hsub : ball b₀ (min r t) ⊆ U := (ball_subset_ball (min_le_right r t)).trans hRU
  refine ⟨min r t,C,L,lt_min hr ht,hC,hL,hsub,hD.mono hsub,
    fun b hb => hDiff b (ball_subset_ball (min_le_left r t) hb),?_⟩
  intro b hb x hx v
  have hA := hF b (hsub hb)
  have hCont : ContDiffAt ℝ (1 : ℕ) F b := hA.contDiffAt
  simpa only [iteratedFDeriv_one_apply] using
    iteratedFDeriv_chartBesselContinuousRep_apply hs h₀ (hU.mem_nhds (hsub hb)) hΩ hx
      1 hCont hRep (fun _ => v)

end Schauder.Analyticity
