import Schauder.Analyticity.ProjectedSystem.AreaVariation.ChartAreaCovectorSobolev
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Weighted chart moments of a Sobolev first variation -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal Topology

noncomputable section

variable {E P : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P] {s : ℝ}

/-- Integration of the continuous Sobolev representative against a fixed
integrable chart weight is a bounded linear functional. -/
def chartBesselWeightedIntegralL (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (μ : Measure E) (w : E → ℂ) (hw : Integrable w μ) : H^{s}(E) →L[ℂ] ℂ := by
  let C := (exists_norm_chartBesselPointEvalL_le hs h₀).choose
  have hC : ∀ x : E, ‖chartBesselPointEvalL hs h₀ x‖ ≤ C :=
    (exists_norm_chartBesselPointEvalL_le hs h₀).choose_spec.2
  have hNorm (u : H^{s}(E)) (x : E) : ‖chartBesselPointEvalL hs h₀ x u‖ ≤ C * ‖u‖ :=
    ((chartBesselPointEvalL hs h₀ x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hInt (u : H^{s}(E)) : Integrable (fun x => w x * chartBesselPointEvalL hs h₀ x u) μ :=
    hw.mul_bdd (chartBesselContinuousRep hs h₀ u).continuous.aestronglyMeasurable
      (Eventually.of_forall (hNorm u))
  let L : H^{s}(E) →ₗ[ℂ] ℂ :=
    { toFun := fun u => ∫ x, w x * chartBesselPointEvalL hs h₀ x u ∂μ
      map_add' := fun u v => by
        simp only [map_add, mul_add, integral_add (hInt u) (hInt v)]
      map_smul' := fun c u => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm, integral_const_mul] }
  refine L.mkContinuous (C * ∫ x, ‖w x‖ ∂μ) fun u => ?_
  change ‖∫ x, w x * chartBesselPointEvalL hs h₀ x u ∂μ‖ ≤ _
  calc
    _ ≤ ∫ x, ‖w x * chartBesselPointEvalL hs h₀ x u‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖w x‖ * (C * ‖u‖) ∂μ :=
      integral_mono_ae (hInt u).norm (hw.norm.mul_const _) <| Eventually.of_forall fun x => by
        simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hNorm u x) (norm_nonneg (w x))
    _ = _ := by rw [integral_mul_const]; ring

@[simp] theorem chartBesselWeightedIntegralL_apply (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    (μ : Measure E) (w : E → ℂ) (hw : Integrable w μ) (u : H^{s}(E)) :
    chartBesselWeightedIntegralL hs h₀ μ w hw u = ∫ x, w x * chartBesselPointEvalL hs h₀ x u ∂μ :=
  rfl

/-- A fixed weighted chart area moment has an analytic parameter covector with
a local factorial bound. Pairing its derivative with a parameter direction
is the weighted integral of the exact pointwise chart covector. For a
normalized area lift, take `J` to be the normalized representative. -/
theorem exists_analytic_chartWeightedAreaCovector_of_areaLift
    (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s)
    {b₀ : P} {U : Set P} (hU : IsOpen U) (hb₀ : b₀ ∈ U) {Ω : Set E} (hΩ : IsOpen Ω)
    {F : P → H^{s}(E)} (hF : AnalyticOnNhd ℝ F U) (J : P → E → ℂ)
    (hRep : ∀ b ∈ U, ContinuousOn (J b) Ω ∧
      (inclusionLp h₀ (F b) : E → ℂ) =ᵐ[(volume : Measure E).restrict Ω] J b)
    (w : E → ℂ) (hw : Integrable w ((volume : Measure E).restrict Ω)) :
    let L := chartBesselWeightedIntegralL hs h₀ ((volume : Measure E).restrict Ω) w hw
    let I : P → ℂ := fun b => ∫ x in Ω, w x * J b x
    ∃ r C K : ℝ, 0 < r ∧ 0 < C ∧ 0 < K ∧ ball b₀ r ⊆ U ∧
      AnalyticOnNhd ℝ (fderiv ℝ I) (ball b₀ r) ∧
      (∀ b ∈ ball b₀ r, ∀ m : ℕ,
        ‖iteratedFDeriv ℝ m (fderiv ℝ I) b‖ ≤ (m.factorial : ℝ) * (C * K ^ m)) ∧
      ∀ b ∈ ball b₀ r, ∀ v : P,
        fderiv ℝ I b v = L (fderiv ℝ F b v) ∧
        fderiv ℝ I b v = ∫ x in Ω, w x * fderiv ℝ (fun y => J y x) b v := by
  intro L I
  have hEq : EqOn I (L ∘ F) U := by
    intro b hb
    rw [Function.comp_apply, chartBesselWeightedIntegralL_apply]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [chartBesselPointEvalL_eq_of_ae_eq_on hs h₀ hΩ (hRep b hb).1 (hRep b hb).2 hx]
  have hI : AnalyticOnNhd ℝ I U := by
    intro b hb
    exact (((L.restrictScalars ℝ).analyticAt (F b)).comp (hF b hb)).congr
      (hEq.eventuallyEq_of_mem (hU.mem_nhds hb)).symm
  have hD := hI.fderiv
  obtain ⟨r,C,K,hr,hC,hK,hBounds⟩ :=
    exists_norm_iteratedFDeriv_le_factorial_of_analyticAt (hD b₀ hb₀)
  obtain ⟨t,ht,htU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hb₀)
  have hsub : ball b₀ (min r t) ⊆ U := (ball_subset_ball (min_le_right r t)).trans htU
  refine ⟨min r t,C,K,lt_min hr ht,hC,hK,hsub,hD.mono hsub,
    fun b hb => hBounds b (ball_subset_ball (min_le_left r t) hb),?_⟩
  intro b hb v
  have hbU := hsub hb
  have hnb := hU.mem_nhds hbU
  have h₁ : fderiv ℝ I b v = L (fderiv ℝ F b v) := by
    rw [(hEq.eventuallyEq_of_mem hnb).fderiv_eq]
    change fderiv ℝ ((L.restrictScalars ℝ) ∘ F) b v = _
    rw [(L.restrictScalars ℝ).fderiv_comp_left (hF b hbU).differentiableAt]
    rfl
  refine ⟨h₁,?_⟩
  rw [h₁, chartBesselWeightedIntegralL_apply]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  have hPoint := iteratedFDeriv_chartBesselContinuousRep_apply hs h₀ hnb hΩ hx 1
    ((hF b hbU).contDiffAt : ContDiffAt ℝ (1 : ℕ) F b) hRep (fun _ => v)
  simp only [iteratedFDeriv_one_apply] at hPoint
  rw [hPoint]

end
end Schauder.Analyticity
