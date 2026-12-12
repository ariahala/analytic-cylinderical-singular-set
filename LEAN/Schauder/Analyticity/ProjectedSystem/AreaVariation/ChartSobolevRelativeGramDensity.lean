import Schauder.Analyticity.ProjectedSystem.AreaVariation.ChartSobolevGramDensity

/-! # The chart area increment relative to fixed background coefficients -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module
open scoped BesselPotentialSpace ENNReal Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {s : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix multiplication on the left by fixed Sobolev coefficients is a
bounded linear map of the perturbation matrix. -/
noncomputable def chartSobolevLeftMul (hs : finrank ℝ E < 2 * s) (A : ι → ι → H^{s}(E)) :
    (ι → ι → H^{s}(E)) →L[ℂ] (ι → ι → H^{s}(E)) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    ∑ k : ι, (mulCLM hs (A i k)).comp
      ((ContinuousLinearMap.proj (φ := fun _ : ι => H^{s}(E)) j).comp
        (ContinuousLinearMap.proj (φ := fun _ : ι => ι → H^{s}(E)) k))

omit [DecidableEq ι] in
/-- The chart operation agrees almost everywhere with the usual
pointwise matrix product. -/
theorem ae_chartSobolevLeftMul (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (A U : ι → ι → H^{s}(E)) :
    ∀ᵐ x ∂(volume : Measure E), ∀ i j,
      inclusionLp h₀ (chartSobolevLeftMul hs A U i j) x =
        (Matrix.of (fun i j => inclusionLp h₀ (A i j) x) *
          Matrix.of (fun i j => inclusionLp h₀ (U i j) x)) i j := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  let w (k : ι) := mulCLM hs (A i k) (U k j)
  have hSum : chartSobolevLeftMul hs A U i j = ∑ k, w k := by
    simp only [chartSobolevLeftMul, ContinuousLinearMap.pi_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, w]
  have hProducts : ∀ᵐ x ∂(volume : Measure E), ∀ k : ι,
      inclusionLp h₀ (w k) x = inclusionLp h₀ (A i k) x * inclusionLp h₀ (U k j) x :=
    ae_all_iff.2 fun k => by
      filter_upwards [coeFn_toLp_inclusion_mulCLM hs h₀ (A i k) (U k j)] with x hx
      simpa only [w, toLp_inclusion] using hx
  rw [hSum, map_sum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k => inclusionLp h₀ (w k)), hProducts] with x h₁ h₂
  rw [h₁, Finset.sum_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => h₂ k

set_option maxHeartbeats 1200000 in
private theorem exists_chartSobolevRelativeGramDensity
    (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) (A : ι → ι → H^{s}(E)) (a : H^{s}(E)) :
    ∃ (δ : ℝ) (F : (ι → ι → H^{s}(E)) → H^{s}(E)), 0 < δ ∧ F 0 = 0 ∧
      AnalyticOnNhd ℂ F (ball 0 δ) ∧
      ∀ U ∈ ball 0 δ, ∀ᵐ x ∂(volume : Measure E),
        inclusionLp h₀ (F U) x = inclusionLp h₀ a x *
          ((Matrix.det (1 + Matrix.of (fun i j => inclusionLp h₀ (A i j) x) *
            Matrix.of (fun i j => inclusionLp h₀ (U i j) x))) ^ (1 / 2 : ℂ) - 1) := by
  obtain ⟨r,G,hr,hG₀,hG,hRep⟩ := exists_chartSobolevGramDensity_analyticOnNhd (E := E) (ι := ι) hs h₀
  let T : (ι → ι → H^{s}(E)) →L[ℂ] (ι → ι → H^{s}(E)) := chartSobolevLeftMul hs A
  let M : H^{s}(E) →L[ℂ] H^{s}(E) := mulCLM hs a
  let F : (ι → ι → H^{s}(E)) → H^{s}(E) := M ∘ G ∘ T
  have hT₀ : T 0 = 0 := map_zero _
  have hBall : ball 0 r ∈ 𝓝 (T 0) := by
    rw [hT₀]
    exact ball_mem_nhds 0 hr
  have hnear : T ⁻¹' ball 0 r ∈ 𝓝 (0 : ι → ι → H^{s}(E)) :=
    T.continuous.continuousAt hBall
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hF : AnalyticOnNhd ℂ F (ball 0 ε) := by
    intro U hU
    have hMG : AnalyticAt ℂ (M ∘ G) (T U) :=
      (M.analyticAt (G (T U))).comp (hG (T U) (hsub hU))
    exact hMG.comp (T.analyticAt U)
  have hF₀ : F 0 = 0 := by simp only [F, Function.comp_apply, hT₀, hG₀, map_zero]
  refine ⟨ε,F,hε,hF₀,hF,?_⟩
  intro U hU
  have hM : ∀ᵐ x ∂(volume : Measure E), inclusionLp h₀ (F U) x =
      inclusionLp h₀ a x * inclusionLp h₀ (G (T U)) x := by
    filter_upwards [coeFn_toLp_inclusion_mulCLM hs h₀ a (G (T U))] with x hx
    simpa only [F, M, Function.comp_apply, toLp_inclusion] using hx
  filter_upwards [hM,hRep (T U) (hsub hU),ae_chartSobolevLeftMul hs h₀ A U] with x h₁ h₂ h₃
  rw [h₁,h₂]
  have hMatrix : Matrix.of (fun i j => inclusionLp h₀ (T U i j) x) =
      Matrix.of (fun i j => inclusionLp h₀ (A i j) x) *
        Matrix.of (fun i j => inclusionLp h₀ (U i j) x) := Matrix.ext h₃
  rw [hMatrix]

/-- Multiplying by the fixed inverse Gram coefficients and fixed model
area factor preserves the small-ball analyticity of the density increment.
The almost-everywhere formula uses just the given coefficient representatives. -/
theorem exists_chartSobolevRelativeGramDensity_analyticOnNhd
    (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) (A : ι → ι → H^{s}(E)) (a : H^{s}(E)) :
    ∃ (δ C L : ℝ) (F : (ι → ι → H^{s}(E)) → H^{s}(E)), 0 < δ ∧ 0 < C ∧ 0 < L ∧ F 0 = 0 ∧
      AnalyticOnNhd ℂ F (ball 0 δ) ∧
      (∀ U ∈ ball 0 δ, ∀ n : ℕ, ‖iteratedFDeriv ℝ n F U‖ ≤ (n.factorial : ℝ) * (C * L ^ n)) ∧
      ∀ U ∈ ball 0 δ, ∀ᵐ x ∂(volume : Measure E),
        inclusionLp h₀ (F U) x = inclusionLp h₀ a x *
          ((Matrix.det (1 + Matrix.of (fun i j => inclusionLp h₀ (A i j) x) *
            Matrix.of (fun i j => inclusionLp h₀ (U i j) x))) ^ (1 / 2 : ℂ) - 1) := by
  obtain ⟨ε,F,hε,hF₀,hF,hRep⟩ := exists_chartSobolevRelativeGramDensity hs h₀ A a
  have hReal : AnalyticAt ℝ F 0 := (hF 0 (mem_ball_self hε)).restrictScalars
  obtain ⟨ρ,C,L,hρ,hC,hL,hDiff⟩ := exists_norm_iteratedFDeriv_le_factorial_of_analyticAt hReal
  have hεsub : ball (0 : ι → ι → H^{s}(E)) (min ε ρ) ⊆ ball 0 ε := ball_subset_ball (min_le_left _ _)
  have hρsub : ball (0 : ι → ι → H^{s}(E)) (min ε ρ) ⊆ ball 0 ρ := ball_subset_ball (min_le_right _ _)
  exact ⟨min ε ρ,C,L,F,lt_min hε hρ,hC,hL,hF₀,hF.mono hεsub,
    fun U hU => hDiff U (hρsub hU), fun U hU => hRep U (hεsub hU)⟩

/-- Pointwise identification with the real area increment when the fixed
matrix is a left inverse of the background Gram matrix and the two
determinants are real and nonnegative. -/
theorem relativeGramDensity_eq_sqrt_sub_sqrt
    (A B U : Matrix ι ι ℂ) (hAB : A * B = 1) {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hcB : B.det = (c : ℂ)) (hdU : (B + U).det = (d : ℂ)) :
    (Real.sqrt c : ℂ) * (((1 + A * U).det) ^ (1 / 2 : ℂ) - 1) = ((Real.sqrt d - Real.sqrt c : ℝ) : ℂ) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hDetAB : A.det * (c : ℂ) = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one, hcB] using congrArg Matrix.det hAB
  have hRel : (1 + A * U).det = (d : ℂ) / c := by
    rw [← hAB, ← Matrix.mul_add, Matrix.det_mul, hdU]
    apply (eq_div_iff hc').2
    calc
      _ = (A.det * (c : ℂ)) * (d : ℂ) := by ring
      _ = _ := by rw [hDetAB, one_mul]
  have hRoot : ((↑(d / c) : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt (d / c) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg hd hc.le)]
    norm_num
  rw [hRel, ← Complex.ofReal_div, hRoot, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_div hd]
  field_simp [(Real.sqrt_pos.mpr hc).ne']

end Schauder.Analyticity
