import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.LocalRepresentative
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Continuous representatives of functions with continuous weak gradients -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Topology

variable {V E : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [BorelSpace V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure V} [μ.IsAddHaarMeasure] {Ω : Opens V}
  {u : V → E} {g : V → V →L[ℝ] E}

set_option maxHeartbeats 400000 in
/-- A locally integrable distributional primitive of a continuous field has a
continuous representative. Mollification recovers the value almost everywhere.
Convergence of the mollified derivatives propagates convergence of the values
from one such point to its entire ball. -/
theorem exists_continuousOn_ae_eq_of_continuous_weak_fderiv
    (h : TauCeti.HasWeakFDerivOn μ Ω u g) (hg : ContinuousOn g Ω) :
    ∃ v : V → E, ContinuousOn v Ω ∧ u =ᵐ[μ.restrict Ω] v := by
  classical
  let := h.completeSpace
  simp_rw [← contDiffOn_zero (𝕜 := ℝ)]
  apply TauCeti.exists_contDiffOn_ae_eq_of_locally
  intro x hx
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
  let B := ball x r
  let D := ball x (r/2)
  let ΩB : Opens V := ⟨B,isOpen_ball⟩
  have hB : ΩB ≤ Ω := ball_subset_closedBall.trans hsub
  have hDB : D ⊆ B := ball_subset_ball (half_le_self hr.le)
  have huB : IntegrableOn u B μ :=
    (h.locallyIntegrableOn.integrableOn_compact_subset hsub (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hgB : IntegrableOn g B μ :=
    ((hg.mono hsub).integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  let rad (i : ℕ) := (r/4) * (1 / ((i : ℝ) + 1))
  have hrad (i : ℕ) : 0 < rad i := by dsimp [rad]; positivity
  let φ : ℕ → ContDiffBump (0 : V) := fun i => ⟨rad i / 2, rad i, half_pos (hrad i),
    half_lt_self (hrad i)⟩
  have hφ : Tendsto (fun i => (φ i).rOut) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := r/4)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  let f := fun i => B.indicator u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip,μ] (φ i).normed μ
  let G := fun i => B.indicator g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip,μ] (φ i).normed μ
  have hG : TendstoUniformlyOn G (B.indicator g) atTop D :=
    ContDiffBump.tendstoUniformlyOn_convolution_indicator_ball hr (hg.mono hB) hφ
  have hD (i : ℕ) (y : V) (hy : y ∈ D) : HasFDerivAt (f i) (G i y) y := by
    apply (h.mono hB).hasFDerivAt_indicator_convolution_normed
      (memLp_one_iff_integrable.mpr huB) (memLp_one_iff_integrable.mpr hgB) le_rfl le_rfl
    apply Metric.closedBall_subset_ball'
    have hi : (φ i).rOut ≤ r/4 := by
      change r/4 * _ ≤ _
      exact mul_le_of_le_one_right (by positivity) (by apply (div_le_iff₀ (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) i])
    have hy' : dist y x < r/2 := mem_ball.mp hy
    linarith
  have hAE : ∀ᵐ y ∂μ, Tendsto (fun i => f i y) atTop (𝓝 (B.indicator u y)) := by
    have hratio : ∀ᶠ i in atTop, (φ i).rOut ≤ 2 * (φ i).rIn :=
      Eventually.of_forall fun i => by change rad i ≤ 2 * (rad i / 2); linarith
    simpa only [f, convolution_flip] using
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ hratio
        (huB.integrable_indicator measurableSet_ball).locallyIntegrable
  obtain ⟨y,hy,hfy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos μ x (half_pos hr)).ne' (ae_restrict_of_ae (s := D) hAE)
  let v (z : V) := limUnder atTop (fun i => f i z)
  have hv (z : V) (hz : z ∈ D) : Tendsto (fun i => f i z) atTop (𝓝 (v z)) :=
    CauchySeq.tendsto_limUnder (cauchy_map_of_uniformCauchySeqOn_fderiv isOpen_ball (convex_ball x (r/2)).isPreconnected
      hG.uniformCauchySeqOn hD hy hz hfy.cauchy_map)
  refine ⟨D,ball_mem_nhds x (half_pos hr),v,contDiffOn_zero.mpr ?_,?_⟩
  · intro z hz
    exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hG hD hv hz).continuousAt.continuousWithinAt
  · filter_upwards [ae_restrict_of_ae hAE, ae_restrict_mem (μ := μ) measurableSet_ball] with z hz hDz
    simpa only [indicator_of_mem (hDB hDz) u] using tendsto_nhds_unique hz (hv z hDz)

end Schauder.Analyticity
