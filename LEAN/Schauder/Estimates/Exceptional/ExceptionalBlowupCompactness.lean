import Mathlib
import TauCeti.Topology.EMetricSpace.Ascoli

/-! Compactness for a blow-up sequence whose domains exhaust an open set. -/

namespace Schauder

open Filter Metric Set
open scoped ENNReal Topology

/-- Eventual pointwise bounds and a uniform eventual Hölder estimate on a
ball about each point give a locally uniformly convergent subsequence. -/
theorem exists_tendstoLocallyUniformlyOn_subseq_of_eventually_local_holder
    {V E : Type*} [MetricSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup E] [ProperSpace E]
    {Ω : Set V} (hΩ : IsOpen Ω) {α : ℝ} (hα : 0 < α) (u : ℕ → V → E)
    (hbd : ∀ x ∈ Ω, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop, ‖u j x‖ ≤ M)
    (hlocal : ∀ x ∈ Ω, ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ᶠ j in atTop,
      ∀ y ∈ ball x r ∩ Ω, dist (u j x) (u j y) ≤ M * dist x y ^ α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : V → E,
      TendstoLocallyUniformlyOn (fun j => u (φ j)) v atTop Ω := by
  classical
  let w (j : ℕ) (x : Ω) := u j x.val
  let K (x : Ω) := range (fun j => w j x)
  have hK (x : Ω) {z : ℕ → E} (hz : ∀ j, z j ∈ K x) :
      ∃ y, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 y) := by
    obtain ⟨M, hM, htail⟩ := hbd x.val x.property
    obtain ⟨N, hN⟩ := eventually_atTop.mp htail
    let A := M + ∑ j ∈ Finset.range N, ‖w j x‖
    have hA (j : ℕ) : ‖w j x‖ ≤ A := by
      by_cases hj : j < N
      · exact (Finset.single_le_sum (fun k _ => norm_nonneg (w k x))
          (Finset.mem_range.mpr hj)).trans (le_add_of_nonneg_left hM)
      · exact (hN j (le_of_not_gt hj)).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    have hzA (j : ℕ) : z j ∈ closedBall 0 A := by
      obtain ⟨i, hi⟩ := hz j
      rw [← hi, mem_closedBall_zero_iff]
      exact hA i
    obtain ⟨y, _, φ, hφ, hy⟩ := (isCompact_closedBall (0 : E) A).isSeqCompact hzA
    exact ⟨y, φ, hφ, hy⟩
  let ω (x y : Ω) := limsup (fun j => edist (w j x) (w j y)) atTop
  have hωle (x y : Ω) (M r : ℝ) (hy : y.val ∈ ball x.val r)
      (h : ∀ᶠ j in atTop, ∀ z ∈ ball x.val r ∩ Ω,
        dist (u j x.val) (u j z) ≤ M * dist x.val z ^ α) :
      ω x y ≤ ENNReal.ofReal (M * dist x.val y.val ^ α) := by
    have hb : ∀ᶠ j in atTop, edist (w j x) (w j y) ≤ ENNReal.ofReal (M * dist x.val y.val ^ α) := by
      filter_upwards [h] with j hj
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hj y.val ⟨hy, y.property⟩)
    exact limsup_le_of_le (h := hb)
  have hω (x : Ω) : Tendsto (ω x) (𝓝 x) (𝓝 0) := by
    obtain ⟨r, M, hr, _, hb⟩ := hlocal x.val x.property
    have hc : Continuous (fun y : Ω => dist x.val y.val) :=
      continuous_const.dist continuous_subtype_val
    have hdist : Tendsto (fun y : Ω => dist x.val y.val) (𝓝 x) (𝓝 0) := by
      simpa only [dist_self] using (hc.continuousAt (x := x)).tendsto
    have hdom : ∀ᶠ y : Ω in 𝓝 x, y.val ∈ ball x.val r :=
      continuous_subtype_val.continuousAt (ball_mem_nhds _ hr)
    have hlim : Tendsto (fun y : Ω => ENNReal.ofReal (M * dist x.val y.val ^ α)) (𝓝 x) (𝓝 0) := by
      have hpow : Tendsto (fun y : Ω => dist x.val y.val ^ α) (𝓝 x) (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow hα.ne'] using
          (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp hdist
      have hzero : ContinuousAt ENNReal.ofReal 0 := ENNReal.continuous_ofReal.continuousAt
      have hprod := hpow.const_mul M
      rw [mul_zero] at hprod
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using hzero.tendsto.comp hprod
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) (hdom.mono fun y hy => hωle x y M r hy hb)
  have hd ⦃v w : ℕ → E⦄ ⦃x y : E⦄ (hv : Tendsto v atTop (𝓝 x))
      (hw : Tendsto w atTop (𝓝 y)) : edist x y ≤ liminf (fun j => edist (v j) (w j)) atTop :=
    (hv.edist hw).liminf_eq.ge
  obtain ⟨φ, hφ, z, hz, hmod⟩ := TauCeti.tendsto_subseq_of_limsup_edist_le (l := 𝓝) hd
    (fun j x => ⟨j, rfl⟩ : ∀ j x, w j x ∈ K x) hK (fun _ _ => le_rfl) hω
  let v (x : V) : E := if hx : x ∈ Ω then z ⟨x, hx⟩ else 0
  refine ⟨φ, hφ, v, Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
  intro ε hε x hx
  obtain ⟨r, M, hr, hM, hb⟩ := hlocal x hx
  have hsmall : ∀ᶠ y in 𝓝 x, M * dist x y ^ α < ε / 3 := by
    have ht : ContinuousAt (fun y => M * dist x y ^ α) x :=
      continuousAt_const.mul ((continuous_const.dist continuous_id).continuousAt.rpow_const
        (Or.inr hα.le))
    apply ht.eventually_lt (continuousAt_const (y := ε / 3))
    simpa only [dist_self, Real.zero_rpow hα.ne', mul_zero] using (by positivity : 0 < ε / 3)
  let U := ball x r ∩ {y | M * dist x y ^ α < ε / 3} ∩ Ω
  have hU : U ∈ 𝓝[Ω] x := by
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨ball x r ∩ {y | M * dist x y ^ α < ε / 3},
        inter_mem (ball_mem_nhds _ hr) hsmall, Subset.rfl⟩
  refine ⟨U, hU, ?_⟩
  have hxlim : Tendsto (fun j => u (φ j) x) atTop (𝓝 (v x)) := by
    simpa only [v, dite_eq_left hx] using hz ⟨x, hx⟩
  filter_upwards [hφ.tendsto_atTop.eventually hb, (Metric.tendsto_nhds.mp hxlim) (ε / 3) (by positivity)]
    with j hj hjx y hy
  obtain ⟨⟨hyr, hyε⟩, hyΩ⟩ := hy
  change M * dist x y ^ α < ε / 3 at hyε
  have h₁ : dist (v x) (v y) ≤ M * dist x y ^ α := by
    have hmod' := (hmod ⟨x, hx⟩ ⟨y, hyΩ⟩).trans (hωle ⟨x, hx⟩ ⟨y, hyΩ⟩ M r hyr hb)
    simpa only [v, dite_eq_left hx, dite_eq_left hyΩ, edist_dist,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (Real.rpow_nonneg dist_nonneg _))] using hmod'
  have h₂ := hj y ⟨hyr, hyΩ⟩
  rw [dist_comm] at h₁ hjx
  exact (dist_triangle4 (v y) (v x) (u (φ j) x) (u (φ j) y)).trans_lt (by linarith)

end Schauder
