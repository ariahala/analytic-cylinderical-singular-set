import Schauder.Analyticity.Foundations.SharedAnalysis.AnalyticLocalDerivativeBounds
import Schauder.Analyticity.ProjectedSystem.AreaVariation.ChartSobolevDeterminantIncrement
import Schauder.Analyticity.Foundations.SharedAnalysis.SobolevAnalyticAlgebra

/-! # The Sobolev area density of a Gram matrix near the identity -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ENNReal Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {s : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The area density increment of a Sobolev matrix field near the identity
is analytic in the matrix increments. Its canonical representative is
almost everywhere the principal square root of the determinant, minus one. -/
theorem exists_chartSobolevGramDensity_analyticOnNhd
    (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) :
    ∃ (δ : ℝ) (G : (ι → ι → H^{s}(E)) → H^{s}(E)), 0 < δ ∧ G 0 = 0 ∧
      AnalyticOnNhd ℂ G (ball 0 δ) ∧ ∀ U ∈ ball 0 δ,
        ∀ᵐ x ∂(volume : Measure E),
          inclusionLp h₀ (G U) x =
            (Matrix.det (1 + Matrix.of (fun i j => inclusionLp h₀ (U i j) x))) ^
              (1 / 2 : ℂ) - 1 := by
  obtain ⟨r,F,hr,hF,hFrep⟩ := exists_sobolev_halfPower_analyticOnNhd hs h₀
  let D (U : ι → ι → H^{s}(E)) := chartSobolevDeterminantIncrement hs U
  have hD (U : ι → ι → H^{s}(E)) : AnalyticAt ℂ D U :=
    analyticAt_chartSobolevDeterminantIncrement hs U
  have hD0 : D 0 = 0 := chartSobolevDeterminantIncrement_zero hs
  have hr' : 0 < (r : ℝ≥0∞) := by exact_mod_cast hr
  have hnear : D ⁻¹' eball 0 (r : ℝ≥0∞) ∈ 𝓝 (0 : ι → ι → H^{s}(E)) :=
    (hD 0).continuousAt (hD0 ▸ eball_mem_nhds (0 : H^{s}(E)) hr')
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hdom (U : ι → ι → H^{s}(E)) (hU : U ∈ ball 0 δ) :
      D U ∈ eball 0 (r : ℝ≥0∞) := hsub hU
  have hG0 : F (D 0) = 0 := by
    apply inclusionLp_injective h₀
    rw [map_zero]
    apply Lp.ext
    have hrep := hFrep 0 (mem_eball_self hr')
    rw [hD0]
    filter_upwards [hrep, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx hzero
    rw [← toLp_inclusion, hx, toLp_inclusion, map_zero, hzero]
    simp
  refine ⟨δ,F ∘ D,hδ,hG0,fun U hU => (hF (D U) (hdom U hU)).comp (hD U),?_⟩
  intro U hU
  have hrep := hFrep (D U) (hdom U hU)
  filter_upwards [hrep,ae_chartSobolevDeterminantIncrement hs h₀ U] with x hroot hdet
  change inclusionLp h₀ (F (D U)) x = _
  rw [← toLp_inclusion,hroot,toLp_inclusion,show D U = chartSobolevDeterminantIncrement hs U from rfl,
    hdet,← add_sub_assoc,add_sub_cancel_left]

/-- On fields with an almost everywhere nonnegative real determinant,
the analytic Sobolev density has the usual real square-root representative. -/
theorem exists_chartSobolevGramDensity_analyticOnNhd_real
    (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) :
    ∃ (δ : ℝ) (G : (ι → ι → H^{s}(E)) → H^{s}(E)), 0 < δ ∧ G 0 = 0 ∧
      AnalyticOnNhd ℂ G (ball 0 δ) ∧ ∀ U ∈ ball 0 δ, ∀ d : E → ℝ,
        (∀ᵐ x ∂(volume : Measure E), 0 ≤ d x ∧
          Matrix.det (1 + Matrix.of (fun i j => inclusionLp h₀ (U i j) x)) = (d x : ℂ)) →
        ∀ᵐ x ∂(volume : Measure E), inclusionLp h₀ (G U) x = ((Real.sqrt (d x) - 1 : ℝ) : ℂ) := by
  obtain ⟨δ,G,hδ,hzero,hG,hrep⟩ :=
    exists_chartSobolevGramDensity_analyticOnNhd (ι := ι) hs h₀
  refine ⟨δ,G,hδ,hzero,hG,?_⟩
  intro U hU d hd
  filter_upwards [hrep U hU,hd] with x hx hdx
  rw [hx,hdx.2,Complex.ofReal_sub,Complex.ofReal_one,Real.sqrt_eq_rpow,Complex.ofReal_cpow hdx.1]
  norm_num

/-- The chart area density has uniform real Fréchet derivative estimates
of factorial size on a smaller Sobolev ball. These estimates apply to the
same map that realizes the principal pointwise density. -/
theorem exists_chartSobolevGramDensity_factorial_bound
    (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) :
    ∃ (δ C L : ℝ) (G : (ι → ι → H^{s}(E)) → H^{s}(E)), 0 < δ ∧ 0 < C ∧ 0 < L ∧ G 0 = 0 ∧
      AnalyticOnNhd ℂ G (ball 0 δ) ∧
      (∀ U ∈ ball 0 δ, ∀ n : ℕ,
        ‖iteratedFDeriv ℝ n G U‖ ≤ (n.factorial : ℝ) * (C * L ^ n)) ∧
      ∀ U ∈ ball 0 δ, ∀ᵐ x ∂(volume : Measure E),
        inclusionLp h₀ (G U) x =
          (Matrix.det (1 + Matrix.of (fun i j => inclusionLp h₀ (U i j) x))) ^ (1 / 2 : ℂ) - 1 := by
  obtain ⟨r,G,hr,hzero,hG,hrep⟩ := exists_chartSobolevGramDensity_analyticOnNhd (ι := ι) hs h₀
  have hReal : AnalyticAt ℝ G 0 := (hG 0 (mem_ball_self hr)).restrictScalars
  obtain ⟨ρ,C,L,hρ,hC,hL,hDiff⟩ := exists_norm_iteratedFDeriv_le_factorial_of_analyticAt hReal
  have hrsub : ball (0 : ι → ι → H^{s}(E)) (min r ρ) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hρsub : ball (0 : ι → ι → H^{s}(E)) (min r ρ) ⊆ ball 0 ρ := ball_subset_ball (min_le_right _ _)
  exact ⟨min r ρ,C,L,G,lt_min hr hρ,hC,hL,hzero,hG.mono hrsub,
    fun U hU => hDiff U (hρsub hU),fun U hU => hrep U (hrsub hU)⟩

end Schauder.Analyticity
