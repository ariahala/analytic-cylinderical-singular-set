import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection
import TauCeti.Topology.MetricSpace.Holder

/-! # Quantitative chart restrictions of compatible Hölder curvature fields -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private theorem exists_local_holderCurvatureEvalL_bound (C : AnnularChartCover A)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) :
    ∃ r > (0 : ℝ), ∃ L : ℝ≥0, ∀ F : linkNormalHolderCurvatureSpace C α,
      HolderOnWith (L * ‖F‖₊) α (fun x => holderCurvatureEvalL C α (A.param i x) F) (ball p r) := by
  let x := A.param i
  obtain ⟨j, q, hq, heq⟩ := C.covers (x p)
  let y := A.param (C.index j)
  let T (u : Vec l) := y.symm (x u)
  have heq' : y q = x p := heq
  have hqsource : q ∈ y.source := (C.good j).2
    (closedBall_subset_closedBall (by linarith only [(C.good j).1]) (ball_subset_closedBall hq))
  have htarget : x p ∈ y.target := heq' ▸ y.map_source hqsource
  have hTq : T p = q := by
    change y.symm (x p) = q
    rw [← heq', y.left_inv hqsource]
  have hT : ContDiffAt ℝ 1 T p := A.contDiffAt_transition hp htarget 1
  obtain ⟨L, U, hU, hL⟩ := hT.exists_lipschitzOnWith
  have hnear : {u : Vec l | x u ∈ y.target} ∈ 𝓝 p :=
    (x.continuousAt hp).tendsto (y.open_target.mem_nhds htarget)
  have hcore : {u : Vec l | T u ∈ ball (C.center j) (C.radius j)} ∈ 𝓝 p :=
    hT.continuousAt.tendsto (isOpen_ball.mem_nhds (hTq.symm ▸ hq))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hU hnear) hcore)
  refine ⟨r, hr, L ^ (α : ℝ), fun F => ?_⟩
  let core (u : ball p r) : C.curvatureChartCore j :=
    ⟨T u, ball_subset_closedBall (hball u.property).2⟩
  have heval (u : ball p r) : holderCurvatureEvalL C α (x u) F = F.val j (core u) := by
    have he : x u = y (core u) := (y.right_inv (hball u.property).1.2).symm
    rw [he]
    exact holderCurvatureEvalL_chart C F j (core u)
  have hnorm : ‖F.val j‖₊ ≤ ‖F‖₊ := by
    exact_mod_cast norm_le_pi_norm F.val j
  have hF : HolderWith ‖F‖₊ α (F.val j) := (F.val j).holderWith_nnnorm.mono hnorm
  refine HolderOnWith.of_dist_le fun u hu v hv => ?_
  change dist (holderCurvatureEvalL C α (x u) F) (holderCurvatureEvalL C α (x v) F) ≤ _
  rw [heval ⟨u, hu⟩, heval ⟨v, hv⟩]
  have hdist : dist (core ⟨u, hu⟩) (core ⟨v, hv⟩) ≤ (L : ℝ) * dist u v :=
    hL.dist_le_mul u (hball hu).1.1 v (hball hv).1.1
  calc
    _ ≤ (‖F‖₊ : ℝ) * ((L : ℝ) * dist u v) ^ (α : ℝ) := hF.dist_le_of_le hdist
    _ = _ := by
      rw [NNReal.coe_mul, NNReal.coe_rpow, Real.mul_rpow L.coe_nonneg dist_nonneg]
      ring

/-- The Hölder constant of a compatible curvature field on a compact subset
of any chart is bounded by the global curvature norm times an atlas-dependent
constant. The constant is chosen before the curvature field. -/
theorem exists_holderOnWith_holderCurvatureEvalL_on_compact_chart
    (C : AnnularChartCover A) (i : Fin A.count) {K : Set (Vec l)}
    (hK : IsCompact K) (hsource : K ⊆ (A.param i).source) :
    ∃ B : ℝ≥0, ∀ F : linkNormalHolderCurvatureSpace C α,
      HolderOnWith (B * ‖F‖₊) α (fun x => holderCurvatureEvalL C α (A.param i x) F) K := by
  classical
  choose! r hr L hL using fun p (hp : p ∈ K) =>
    exists_local_holderCurvatureEvalL_bound (α := α) C i (hsource hp)
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun p => ball p (r p))
    (fun p hp => ball_mem_nhds p (hr p hp))
  obtain ⟨δ, hδ, hclose⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun p : t => ball (p : Vec l) (r p)) (fun _ => isOpen_ball) (by
      intro p hp
      obtain ⟨q, hqt, hpq⟩ := mem_iUnion₂.1 (hcover hp)
      exact mem_iUnion.2 ⟨⟨q, hqt⟩, hpq⟩)
  let B : ℝ≥0 := ∑ p ∈ t, L p
  let δ₀ : ℝ≥0 := ⟨δ, hδ.le⟩
  refine ⟨B + 2 * δ₀ ^ (-(α : ℝ)), fun F => ?_⟩
  have hc : B * ‖F‖₊ + (2 * ‖F‖₊) * δ₀ ^ (-(α : ℝ)) =
      (B + 2 * δ₀ ^ (-(α : ℝ))) * ‖F‖₊ := by ring
  rw [← hc]
  refine HolderOnWith.of_dist_lt_of_dist_le (δ := δ₀) hδ ?_ ?_
  · intro p hp q _ hpq
    obtain ⟨z, hz⟩ := hclose p hp
    have hpz : p ∈ ball (z : Vec l) (r z) := hz (mem_ball_self hδ)
    have hqz : q ∈ ball (z : Vec l) (r z) := hz (by rwa [mem_ball, dist_comm])
    have hzL : L z ≤ B := Finset.single_le_sum (f := L) (fun _ _ => zero_le) z.property
    exact ((hL z (htK z z.property) F).mono_const
      (mul_le_mul_of_nonneg_right hzL (show 0 ≤ ‖F‖₊ from zero_le))).dist_le hpz hqz
  · intro p _ q _
    push_cast
    exact (dist_le_norm_add_norm _ _).trans (by
      linarith only [norm_holderCurvatureEvalL_apply_le C F (A.param i p),
        norm_holderCurvatureEvalL_apply_le C F (A.param i q)])

end Schauder.Analyticity
