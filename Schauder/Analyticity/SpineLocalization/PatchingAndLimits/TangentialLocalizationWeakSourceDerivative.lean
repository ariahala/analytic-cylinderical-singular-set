import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationSourceDerivative
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! A continuous weak axial derivative is the classical slice derivative. -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Topology

set_option maxHeartbeats 850000 in
private theorem hasLineDerivAt_of_continuous_weak
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure V} [μ.IsAddHaarMeasure] {Ω : Opens V}
    {u u' : V → E} {e x : V} (h : TauCeti.HasWeakLineDerivOn μ Ω u u' e)
    (hu : ContinuousOn u Ω) (hu' : ContinuousOn u' Ω) (hx : x ∈ Ω) :
    HasLineDerivAt ℝ u (u' x) x e := by
  let : CompleteSpace E := h.completeSpace
  obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  let B := ball x r
  let ΩB : Opens V := ⟨B, isOpen_ball⟩
  have hBΩ : ΩB ≤ Ω := ball_subset_closedBall.trans hrΩ
  let u₀ := B.indicator u
  let u₁ := B.indicator u'
  have hu₀ : Integrable u₀ μ :=
    (((hu.mono hrΩ).integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall).integrable_indicator isOpen_ball.measurableSet
  have hu₁ : Integrable u₁ μ :=
    (((hu'.mono hrΩ).integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall).integrable_indicator isOpen_ball.measurableSet
  have hEq₀ : u =ᵐ[μ.restrict B] u₀ := by
    filter_upwards [ae_restrict_mem (μ := μ) isOpen_ball.measurableSet] with y hy
    exact (indicator_of_mem hy u).symm
  have hEq₁ : u' =ᵐ[μ.restrict B] u₁ := by
    filter_upwards [ae_restrict_mem (μ := μ) isOpen_ball.measurableSet] with y hy
    exact (indicator_of_mem hy u').symm
  have hw : TauCeti.HasWeakLineDerivOn μ ΩB u₀ u₁ e :=
    ((h.mono hBΩ).congr_ae hEq₀).congr_ae_deriv hEq₁
  have hcu₀ : ContinuousOn u₀ B := (hu.mono hBΩ).congr fun y hy => indicator_of_mem hy u
  have hcu₁ : ContinuousOn u₁ B := (hu'.mono hBΩ).congr fun y hy => indicator_of_mem hy u'
  let φ : ℕ → ContDiffBump (0 : V) := fun j =>
    ⟨(1 / ((j : ℝ) + 1)) / 2, 1 / ((j : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  have hφ : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let f (j : ℕ) := u₀ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μ] (φ j).normed μ
  let g (j : ℕ) := u₁ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μ] (φ j).normed μ
  let T (t : ℝ) := x + t • e
  have hT : Tendsto T (𝓝 0) (𝓝 x) := by
    have hc : Continuous T := continuous_const.add (continuous_id.smul continuous_const)
    have ht : Tendsto T (𝓝 (0 : ℝ)) (𝓝 (T 0)) := hc.continuousAt
    rwa [show T 0 = x by simp only [T, zero_smul, add_zero]] at ht
  have hg : TendstoUniformlyOnFilter g u₁ atTop (𝓝 x) := by
    have hcont := hcu₁.continuousAt (ball_mem_nhds x hr)
    simpa only [g, convolution_flip] using
      ContDiffBump.tendstoUniformlyOnFilter_normed_convolution hφ hu₁.aestronglyMeasurable hcont
  have hgLine : TendstoUniformlyOnFilter (fun j => g j ∘ T) (u₁ ∘ T) atTop (𝓝 0) :=
    (hg.comp T).mono_right hT.le_comap
  have hsmall := Metric.eventually_add_dist_lt_of_tendsto_zero (x := x) hr hφ
  have hMap : Tendsto (Prod.map id T) ((atTop : Filter ℕ) ×ˢ 𝓝 (0 : ℝ))
      ((atTop : Filter ℕ) ×ˢ 𝓝 x) :=
    tendsto_id.prodMap hT
  have hfLine : ∀ᶠ q : ℕ × ℝ in atTop ×ˢ 𝓝 0,
      HasDerivAt (f q.1 ∘ T) ((g q.1 ∘ T) q.2) q.2 := by
    filter_upwards [hMap.eventually hsmall] with q hq
    change (φ q.1).rOut + dist (T q.2) x < r at hq
    have hsupp (y : V) (hy : y ∈ tsupport ((φ q.1).normed μ)) : T q.2 - y ∈ ΩB := by
      rw [(φ q.1).tsupport_normed_eq (μ := μ)] at hy
      have hy' : ‖y‖ ≤ (φ q.1).rOut := by simpa only [mem_closedBall, dist_zero_right] using hy
      change dist (T q.2 - y) x < r
      have hd : dist (T q.2 - y) (T q.2) = ‖y‖ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact ((dist_triangle (T q.2 - y) (T q.2) x).trans
        (by rw [hd]; exact add_le_add hy' le_rfl)).trans_lt hq
    have hd := hw.hasLineDerivAt_convolution_right hu₀.locallyIntegrable ((φ q.1).normed μ)
      (φ q.1).contDiff_normed (φ q.1).hasCompactSupport_normed (T q.2) hsupp
    change HasDerivAt (fun a : ℝ => f q.1 (T q.2 + a • e)) (g q.1 (T q.2)) 0 at hd
    have hd' : HasDerivAt (fun a : ℝ => f q.1 (T q.2 + a • e)) (g q.1 (T q.2)) (q.2 - q.2) := by
      rwa [sub_self]
    have he : (fun a : ℝ => f q.1 (T q.2 + (a - q.2) • e)) = f q.1 ∘ T := by
      funext a
      change f q.1 (x + q.2 • e + (a - q.2) • e) = f q.1 (x + a • e)
      rw [add_assoc, ← add_smul, show q.2 + (a - q.2) = a by ring]
    simpa only [he, Function.comp_apply] using hd'.comp_sub_const q.2 q.2
  have hvLine : ∀ᶠ t in 𝓝 (0 : ℝ), Tendsto (fun j => (f j ∘ T) t) atTop (𝓝 ((u₀ ∘ T) t)) := by
    filter_upwards [hT.eventually (ball_mem_nhds x hr)] with t ht
    simp only [f, Function.comp_apply, convolution_flip]
    exact ContDiffBump.convolution_tendsto_right hφ
      (Eventually.of_forall fun _ => hu₀.aestronglyMeasurable)
      ((hcu₀.continuousAt (isOpen_ball.mem_nhds ht)).tendsto.comp tendsto_snd)
      tendsto_const_nhds
  have hd := hasDerivAt_of_tendstoUniformlyOnFilter hgLine hfLine hvLine
  have he : u₀ ∘ T =ᶠ[𝓝 (0 : ℝ)] u ∘ T := by
    filter_upwards [hT.eventually (ball_mem_nhds x hr)] with t ht
    exact indicator_of_mem ht u
  have hx' : (u₁ ∘ T) 0 = u' x := by
    change B.indicator u' (x + (0 : ℝ) • e) = u' x
    rw [zero_smul, add_zero, indicator_of_mem (mem_ball_self hr)]
  rw [hx'] at hd
  exact hd.congr_of_eventuallyEq he.symm

/-- On the open cylinder, continuous representatives of a source and its
weak axial derivative satisfy the classical derivative condition on each slice. -/
theorem hasAxialDerivativeOn_of_hasWeakLineDerivOn
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Vec n} {S : ℝ} {u u' : Point n → E}
    (h : TauCeti.HasWeakLineDerivOn volume
      ⟨cylinder n S, isOpen_Ioo.prod Metric.isOpen_ball⟩ u u' (0, v))
    (hu : ContinuousOn u (cylinder n S)) (hu' : ContinuousOn u' (cylinder n S)) :
    HasAxialDerivativeOn v S u u' := by
  letI : (volume : Measure (Point n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  intro p hp
  have hd := hasLineDerivAt_of_continuous_weak h hu hu' hp
  change HasDerivAt (fun a : ℝ => u (p + a • ((0, v) : Point n))) (u' p) 0 at hd
  have hT (a : ℝ) : spineRescale (a • v) 1 p = p + a • ((0, v) : Point n) := by
    apply Prod.ext
    · simp [spineRescale]
    · simp [spineRescale, add_comm]
  simpa only [hT] using hd

end Schauder.Analyticity
