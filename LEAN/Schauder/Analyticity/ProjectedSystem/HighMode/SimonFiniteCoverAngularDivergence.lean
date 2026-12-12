import Schauder.Analyticity.Foundations.SharedAnalysis.ChartBesselPointwiseEvaluation
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonFiniteCoverWeightedRemainder
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Sobolev.BesselPotential.Operator

/-! # Angular divergence of finite-cover Sobolev remainders -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Module Set
open scoped BesselPotentialSpace ENNReal LineDeriv NNReal SchwartzMap Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

private def besselDirection (v : E) : H^{s + 1}(E) →L[ℂ] H^{s}(E) :=
  BesselPotentialSpace.lineDerivCLM (p := 2) (by norm_num) (by simp) v

/-- The angular divergence is the sum of the distributional derivatives of
its flux components in the fixed chart directions. -/
def chartBesselDivergenceCLM {ι : Type*} [Fintype ι] (direction : ι → E) :
    (ι → H^{s + 1}(E)) →L[ℝ] H^{s}(E) :=
  ∑ j, ((besselDirection (s := s) (direction j)).restrictScalars ℝ).comp
    (ContinuousLinearMap.proj (R := ℝ) j)

private theorem chartBesselPointEvalL_toSchwartz (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (z : 𝓢(E, ℂ)) (x : E) :
    chartBesselPointEvalL hs h₀ x (SchwartzMap.toBesselPotentialSpaceCLM s 2 z) = z x := by
  refine chartBesselPointEvalL_eq_of_ae_eq_on hs h₀
    isOpen_univ z.continuous.continuousOn ?_ (mem_univ x)
  apply ae_restrict_of_ae
  rw [BesselPotentialSpace.inclusionLp_toBesselPotentialSpaceCLM]
  exact z.coeFn_toLp 2

private theorem besselDirection_toSchwartz (v : E) (z : 𝓢(E, ℂ)) :
    besselDirection (s := s) v (SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 z) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (∂_{v} z) := by
  apply BesselPotentialSpace.toDistrCLM_injective
  simp only [besselDirection, BesselPotentialSpace.toDistrCLM_apply,
    BesselPotentialSpace.toDistr_lineDerivCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq z v

private theorem tendstoUniformly_chartBesselContinuousRep (hs : finrank ℝ E < 2 * s)
    (h₀ : 0 ≤ s) {ι : Type*} {l : Filter ι} {u : ι → H^{s}(E)} {w : H^{s}(E)}
    (h : Tendsto u l (𝓝 w)) :
    TendstoUniformly (fun i (x : E) => chartBesselContinuousRep hs h₀ (u i) x)
      (chartBesselContinuousRep hs h₀ w) l := by
  obtain ⟨C, _, hEval⟩ := exists_norm_chartBesselPointEvalL_le hs h₀
  have hw : Tendsto (fun _ : ι => w) l (𝓝 w) := tendsto_const_nhds
  have hlim : Tendsto (fun i => C * ‖u i - w‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using ((h.sub hw).norm.const_mul C)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with i hi x
  change dist (chartBesselPointEvalL hs h₀ x w) (chartBesselPointEvalL hs h₀ x (u i)) < ε
  rw [dist_comm, dist_eq_norm, ← map_sub]
  exact ((chartBesselPointEvalL hs h₀ x).le_of_opNorm_le (hEval x) _).trans_lt hi

set_option maxHeartbeats 450000 in
private theorem hasLineDerivAt_chartBesselContinuousRep (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (hs' : finrank ℝ E < 2 * (s + 1)) (h₁ : 0 ≤ s + 1)
    (v : E) (u : H^{s + 1}(E)) (x : E) :
    HasLineDerivAt ℝ (chartBesselContinuousRep hs' h₁ u : E → ℂ)
      (chartBesselPointEvalL hs h₀ x (besselDirection v u)) x v := by
  let S := SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) (s + 1) 2
  let D := besselDirection (s := s) v
  have hdense : DenseRange S := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (s + 1) (by simp)
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense u)
  choose z hz using ha
  have hS : Tendsto (fun n => S (z n)) atTop (𝓝 u) := by simpa only [hz] using hlim
  have hDu : Tendsto D (𝓝 u) (𝓝 (D u)) := D.continuous.continuousAt
  have hD : Tendsto (fun n => D (S (z n))) atTop (𝓝 (D u)) := hDu.comp hS
  have hU := tendstoUniformly_chartBesselContinuousRep hs' h₁ hS
  have hV := tendstoUniformly_chartBesselContinuousRep hs h₀ hD
  have hZu (n : ℕ) (y : E) : chartBesselContinuousRep hs' h₁ (S (z n)) y = z n y :=
    chartBesselPointEvalL_toSchwartz hs' h₁ (z n) y
  have hZv (n : ℕ) (y : E) : chartBesselContinuousRep hs h₀ (D (S (z n))) y = (∂_{v} (z n)) y := by
    change chartBesselPointEvalL hs h₀ y (besselDirection v (S (z n))) = _
    rw [besselDirection_toSchwartz, chartBesselPointEvalL_toSchwartz]
  let path (t : ℝ) := x + t • v
  have hU' : TendstoUniformly (fun n (t : ℝ) => z n (path t))
      (fun t => chartBesselContinuousRep hs' h₁ u (path t)) atTop := by
    rw [Metric.tendstoUniformly_iff] at hU ⊢
    intro ε hε
    filter_upwards [hU ε hε] with n hn t
    simpa only [hZu] using hn (path t)
  have hV' : TendstoUniformly (fun n (t : ℝ) => (∂_{v} (z n)) (path t))
      (fun t => chartBesselContinuousRep hs h₀ (D u) (path t)) atTop := by
    rw [Metric.tendstoUniformly_iff] at hV ⊢
    intro ε hε
    filter_upwards [hV ε hε] with n hn t
    simpa only [hZv] using hn (path t)
  have hderiv (n : ℕ) (t : ℝ) : HasDerivAt (fun t => z n (path t)) ((∂_{v} (z n)) (path t)) t := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hp : HasDerivAt path v t := by
      simpa only [path, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
    exact ((z n).differentiable (path t)).hasFDerivAt.comp_hasDerivAt t hp
  have hAt : HasDerivAt (fun t => chartBesselContinuousRep hs' h₁ u (path t))
      (chartBesselContinuousRep hs h₀ (D u) (path 0)) (0 : ℝ) :=
    hasDerivAt_of_tendstoUniformly hV' (Eventually.of_forall hderiv) hU'.tendsto_at 0
  simpa only [HasLineDerivAt, path, zero_smul, add_zero, chartBesselPointEvalL_apply] using hAt

/-- Above the point-evaluation threshold the Sobolev divergence has the
ordinary pointwise divergence as its continuous representative. Each flux
component is the continuous representative at order `s + 1`. -/
theorem chartBesselPointEvalL_divergence (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (hs' : finrank ℝ E < 2 * (s + 1)) (h₁ : 0 ≤ s + 1)
    {ι : Type*} [Fintype ι] (direction : ι → E) (u : ι → H^{s + 1}(E)) (x : E) :
    chartBesselPointEvalL hs h₀ x (chartBesselDivergenceCLM (s := s) direction u) =
      ∑ j, lineDeriv ℝ (chartBesselContinuousRep hs' h₁ (u j) : E → ℂ) x (direction j) := by
  simp only [chartBesselDivergenceCLM, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    (hasLineDerivAt_chartBesselContinuousRep hs h₀ hs' h₁ (direction j) (u j) x).lineDeriv.symm

/-- If the real representatives agree with the physical flux on the open
chart, divergence evaluation agrees with its ordinary real derivatives. -/
theorem chartBesselPointEvalL_divergence_real_of_eq_on
    (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (hs' : finrank ℝ E < 2 * (s + 1)) (h₁ : 0 ≤ s + 1)
    {ι : Type*} [Fintype ι] (direction : ι → E) (u : ι → H^{s + 1}(E))
    {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) (flux : ι → E → ℝ)
    (hFlux : ∀ j y, y ∈ Ω → (chartBesselPointEvalL hs' h₁ y (u j)).re = flux j y)
    (hDiff : ∀ j, DifferentiableAt ℝ (flux j) x) :
    (chartBesselPointEvalL hs h₀ x (chartBesselDivergenceCLM (s := s) direction u)).re =
      ∑ j, (fderiv ℝ (flux j) x) (direction j) := by
  simp only [chartBesselDivergenceCLM, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let path (t : ℝ) := x + t • direction j
  have hpath : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, path t ∈ Ω :=
    hpath.continuousAt.preimage_mem_nhds (by simpa only [path, zero_smul, add_zero] using hΩ.mem_nhds hx)
  have hNear : (fun t => flux j (path t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => (chartBesselContinuousRep hs' h₁ (u j) (path t)).re) := by
    filter_upwards [hmem] with t ht
    exact (hFlux j (path t) ht).symm
  have hD : HasDerivAt (fun t => chartBesselContinuousRep hs' h₁ (u j) (path t))
      (chartBesselPointEvalL hs h₀ x (besselDirection (direction j) (u j))) (0 : ℝ) :=
    hasLineDerivAt_chartBesselContinuousRep hs h₀ hs' h₁ (direction j) (u j) x
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hD).congr_of_eventuallyEq hNear
  exact h.deriv.symm.trans (hDiff j).lineDeriv_eq_fderiv

variable {I ι : Type*} [Fintype I] [Fintype ι] {J : I → Type*}
  [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]

/-- Apply the local angular divergence after taking the model-subtracted
flux in each chart. A fixed bounded assembly map may then sum and contract
the patch outputs. -/
def finiteCoverAngularDivergence {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : (I → H^{s}(E)) →L[ℝ] F) (direction : I → ι → E)
    (G : ∀ i, J i → ι → H^{s + 1}(E)) (x : ∀ i, J i) : F :=
  A (fun i => chartBesselDivergenceCLM (direction i) (G i (x i)))

/-- Differentiating the flux in angle and applying a bounded assembly map
preserves the finite-cover quadratic size and two-point cylinder Hölder
estimates, uniformly in the cylinder radius. -/
theorem exists_finiteCoverAngularDivergence_cylHolder_quadratic {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → H^{s}(E)) →L[ℝ] F)
    (direction : I → ι → E) (G : ∀ i, J i → ι → H^{s + 1}(E))
    (hG : ∀ i, ContDiffAt ℝ 2 (G i) 0) (h₀ : ∀ i, G i 0 = 0)
    (h₁ : ∀ i, fderiv ℝ (G i) 0 = 0) :
    ∃ C ≥ 0, ∃ ρ > 0, ∀ {n : ℕ} (α : ℝ≥0) (R B : ℝ), 0 ≤ B → B < ρ →
      (∀ u : Point n → (∀ i, J i), cylHolder α R u ≤ ENNReal.ofReal B →
        cylHolder α R (fun p => finiteCoverAngularDivergence A direction G (u p)) ≤
          ENNReal.ofReal (C * B ^ 2)) ∧
      ∀ (u v : Point n → (∀ i, J i)) (D : ℝ), 0 ≤ D →
        cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R v ≤ ENNReal.ofReal B →
        cylHolder α R (fun p => u p - v p) ≤ ENNReal.ofReal D →
        cylHolder α R (fun p => finiteCoverAngularDivergence A direction G (u p) -
          finiteCoverAngularDivergence A direction G (v p)) ≤ ENNReal.ofReal (C * B * D) := by
  let T (i : I) := chartBesselDivergenceCLM (s := s) (direction i)
  let H (i : I) := T i ∘ G i
  have hH (i : I) : ContDiffAt ℝ 2 (H i) 0 := (T i).contDiff.contDiffAt.comp 0 (hG i)
  have hH₀ (i : I) : H i 0 = 0 := by simp only [H, Function.comp_apply, h₀, map_zero]
  have hH₁ (i : I) : fderiv ℝ (H i) 0 = 0 := by
    have h := (T i).hasFDerivAt.comp 0 ((hG i).differentiableAt (by simp)).hasFDerivAt
    simpa only [h₁, ContinuousLinearMap.comp_zero] using h.fderiv
  obtain ⟨C, hC, ρ, hρ, h⟩ := exists_finiteCoverChartMap_cylHolder_quadratic H hH hH₀ hH₁
  have hMul (a : ℝ) : (‖A‖₊ : ℝ≥0∞) * ENNReal.ofReal a =
      ENNReal.ofReal (‖A‖ * a) := by
    change ‖A‖ₑ * ENNReal.ofReal a = _
    rw [ENNReal.ofReal_mul A.opNorm_nonneg, ofReal_norm]
  refine ⟨‖A‖ * C, by positivity, ρ, hρ, ?_⟩
  intro n α R B hB hSmall
  obtain ⟨hSize, hDiff⟩ := h α R B hB hSmall
  constructor
  · intro u hu
    change cylHolder α R (A ∘ fun p => finiteCoverChartMap H (u p)) ≤ _
    calc
      _ ≤ (‖A‖₊ : ℝ≥0∞) * cylHolder α R (fun p => finiteCoverChartMap H (u p)) :=
        cylHolder_comp_clm_le A le_rfl α R _
      _ ≤ (‖A‖₊ : ℝ≥0∞) * ENNReal.ofReal (C * B ^ 2) := mul_le_mul_right (hSize u hu) _
      _ = _ := by simp only [hMul, mul_assoc]
  · intro u v D hD hu hv huv
    simp only [finiteCoverAngularDivergence, ← map_sub]
    change cylHolder α R (A ∘ fun p => finiteCoverChartMap H (u p) - finiteCoverChartMap H (v p)) ≤ _
    calc
      _ ≤ (‖A‖₊ : ℝ≥0∞) * cylHolder α R
          (fun p => finiteCoverChartMap H (u p) - finiteCoverChartMap H (v p)) :=
        cylHolder_comp_clm_le A le_rfl α R _
      _ ≤ (‖A‖₊ : ℝ≥0∞) * ENNReal.ofReal (C * B * D) := mul_le_mul_right (hDiff u v D hD hu hv huv) _
      _ = _ := by simp only [hMul, mul_assoc]

end
end Schauder.Analyticity
