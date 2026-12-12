import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

/-! # Evaluation of complex chart Sobolev fields -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Module Set TemperedDistribution TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal Topology ZeroAtInfty

noncomputable section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {s : ℝ}

private theorem exists_chartBesselContinuousRep (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (u : H^{s}(E)) : ∃ g : C₀(E, ℂ), inclusionLp h₀ u =ᵐ[volume] g := by
  obtain ⟨g, hg⟩ := (memSobolev_toLp_inclusion h₀ u).exists_zeroAtInftyContinuousMap_ae_eq hs
  exact ⟨g, by simpa only [toLp_inclusion] using hg⟩

/-- The continuous Sobolev representative, characterized by its almost-everywhere values. -/
def chartBesselContinuousRep (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) (u : H^{s}(E)) : C₀(E, ℂ) :=
  (exists_chartBesselContinuousRep hs h₀ u).choose

theorem ae_chartBesselContinuousRep (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) (u : H^{s}(E)) :
    inclusionLp h₀ u =ᵐ[volume] chartBesselContinuousRep hs h₀ u :=
  (exists_chartBesselContinuousRep hs h₀ u).choose_spec

private theorem exists_norm_chartBesselContinuousRep_apply_le (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H^{s}(E)) (x : E), ‖chartBesselContinuousRep hs h₀ u x‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hNorm⟩ := exists_norm_iteratedFDeriv_le_mul_norm_toBesselPotentialSpace
    (F := ℂ) (k := 0) (by simpa using hs)
  refine ⟨C, hC, fun u x => ?_⟩
  have hrep : (inclusion h₀ u).toLp =ᵐ[volume] chartBesselContinuousRep hs h₀ u := by
    simpa only [toLp_inclusion] using ae_chartBesselContinuousRep hs h₀ u
  have hx := hNorm (memSobolev_toLp_inclusion h₀ u) (chartBesselContinuousRep hs h₀ u).continuous
    hrep 0 le_rfl x
  rwa [norm_iteratedFDeriv_zero, toBesselPotentialSpace_memSobolev_toLp_inclusion] at hx

private def chartBesselPointEvalLinear (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) (x : E) :
    H^{s}(E) →ₗ[ℂ] ℂ where
  toFun u := chartBesselContinuousRep hs h₀ u x
  map_add' u v := by
    have hEq : chartBesselContinuousRep hs h₀ (u + v) =ᵐ[(volume : Measure E)]
        (fun z => chartBesselContinuousRep hs h₀ u z + chartBesselContinuousRep hs h₀ v z) := by
      have huv := ae_chartBesselContinuousRep hs h₀ (u + v)
      rw [map_add] at huv
      filter_upwards [huv, ae_chartBesselContinuousRep hs h₀ u, ae_chartBesselContinuousRep hs h₀ v,
        Lp.coeFn_add (inclusionLp h₀ u) (inclusionLp h₀ v)] with z huv hu hv hz
      simpa only [Pi.add_apply, hu, hv] using huv.symm.trans hz
    exact congrFun (Measure.eq_of_ae_eq hEq (chartBesselContinuousRep hs h₀ (u + v)).continuous
      ((chartBesselContinuousRep hs h₀ u).continuous.add
        (chartBesselContinuousRep hs h₀ v).continuous)) x
  map_smul' c u := by
    have hEq : chartBesselContinuousRep hs h₀ (c • u) =ᵐ[(volume : Measure E)]
        (fun z => c • chartBesselContinuousRep hs h₀ u z) := by
      have hcu := ae_chartBesselContinuousRep hs h₀ (c • u)
      rw [map_smul] at hcu
      filter_upwards [hcu, ae_chartBesselContinuousRep hs h₀ u,
        Lp.coeFn_smul c (inclusionLp h₀ u)] with z hcu hu hz
      simpa only [Pi.smul_apply, hu] using hcu.symm.trans hz
    exact congrFun (Measure.eq_of_ae_eq hEq (chartBesselContinuousRep hs h₀ (c • u)).continuous
      ((chartBesselContinuousRep hs h₀ u).continuous.const_smul c)) x

/-- Point evaluation of the continuous representative in the chart Sobolev algebra. -/
def chartBesselPointEvalL (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) (x : E) : H^{s}(E) →L[ℂ] ℂ :=
  let C := (exists_norm_chartBesselContinuousRep_apply_le hs h₀).choose
  (chartBesselPointEvalLinear hs h₀ x).mkContinuous C
    (fun u => (exists_norm_chartBesselContinuousRep_apply_le hs h₀).choose_spec.2 u x)

@[simp] theorem chartBesselPointEvalL_apply (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) (x : E)
    (u : H^{s}(E)) : chartBesselPointEvalL hs h₀ x u = chartBesselContinuousRep hs h₀ u x := rfl

/-- The norms of the evaluation maps are bounded by one constant for the entire chart. -/
theorem exists_norm_chartBesselPointEvalL_le (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖chartBesselPointEvalL hs h₀ x‖ ≤ C := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_chartBesselContinuousRep_apply_le hs h₀
  exact ⟨C, hC, fun x => (chartBesselPointEvalL hs h₀ x).opNorm_le_bound hC
    (fun u => by simpa only [chartBesselPointEvalL_apply] using hBound u x)⟩

/-- Continuous representatives on an open chart are identified by their almost-everywhere values. -/
theorem chartBesselPointEvalL_eq_of_ae_eq_on (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℂ} (hf : ContinuousOn f Ω) {u : H^{s}(E)}
    (hu : (inclusionLp h₀ u : E → ℂ) =ᵐ[(volume : Measure E).restrict Ω] f)
    {x : E} (hx : x ∈ Ω) :
    chartBesselPointEvalL hs h₀ x u = f x := by
  have hcanon : (inclusionLp h₀ u : E → ℂ) =ᵐ[(volume : Measure E).restrict Ω]
      chartBesselContinuousRep hs h₀ u := ae_restrict_of_ae (ae_chartBesselContinuousRep hs h₀ u)
  exact Measure.eqOn_open_of_ae_eq (hcanon.symm.trans hu) hΩ
    (chartBesselContinuousRep hs h₀ u).continuous.continuousOn hf hx

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F : P → H^{s}(E)} {g : P → E → ℂ} {U : Set P} {Ω : Set E} {b : P} {x : E}

omit [NormedSpace ℝ P] in
private theorem eventuallyEq_chartBesselPointEvalL (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (hU : U ∈ 𝓝 b) (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hrep : ∀ a ∈ U, ContinuousOn (g a) Ω ∧
      (inclusionLp h₀ (F a) : E → ℂ) =ᵐ[(volume : Measure E).restrict Ω] g a) :
    (fun a => g a x) =ᶠ[𝓝 b] (chartBesselPointEvalL hs h₀ x) ∘ F := by
  filter_upwards [hU] with a ha
  exact (chartBesselPointEvalL_eq_of_ae_eq_on hs h₀ hΩ (hrep a ha).1 (hrep a ha).2 hx).symm

/-- A continuous spatial representative of a Bessel-valued real analytic family
is real analytic in the parameters at each chart point. -/
theorem analyticAt_of_chartBesselContinuousRep (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (hU : U ∈ 𝓝 b) (hΩ : IsOpen Ω) (hx : x ∈ Ω) (hF : AnalyticAt ℝ F b)
    (hrep : ∀ a ∈ U, ContinuousOn (g a) Ω ∧
      (inclusionLp h₀ (F a) : E → ℂ) =ᵐ[(volume : Measure E).restrict Ω] g a) :
    AnalyticAt ℝ (fun a => g a x) b :=
  ((((chartBesselPointEvalL hs h₀ x).restrictScalars ℝ).analyticAt (F b)).comp hF).congr
    (eventuallyEq_chartBesselPointEvalL hs h₀ hU hΩ hx hrep).symm

/-- Every available iterated real parameter derivative of the pointwise
representative is the evaluation of the corresponding Sobolev derivative. -/
theorem iteratedFDeriv_chartBesselContinuousRep_apply (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (hU : U ∈ 𝓝 b) (hΩ : IsOpen Ω) (hx : x ∈ Ω) (m : ℕ) (hF : ContDiffAt ℝ m F b)
    (hrep : ∀ a ∈ U, ContinuousOn (g a) Ω ∧
      (inclusionLp h₀ (F a) : E → ℂ) =ᵐ[(volume : Measure E).restrict Ω] g a)
    (v : Fin m → P) : iteratedFDeriv ℝ m (fun a => g a x) b v =
    chartBesselPointEvalL hs h₀ x (iteratedFDeriv ℝ m F b v) := by
  have heq := (eventuallyEq_chartBesselPointEvalL hs h₀ hU hΩ hx hrep).iteratedFDeriv ℝ m
  rw [heq.eq_of_nhds]
  let ev := (chartBesselPointEvalL hs h₀ x).restrictScalars ℝ
  change iteratedFDeriv ℝ m (ev ∘ F) b v = ev (iteratedFDeriv ℝ m F b v)
  rw [ev.iteratedFDeriv_comp_left hF le_rfl]
  rfl

end
end Schauder.Analyticity
