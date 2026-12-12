import Mathlib

/-!
# Bounded Hilbert-space lifts of strong limits
-/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped InnerProductSpace Topology

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A strong limit of continuous linear images of bounded Hilbert vectors
has a preimage with the same bound. The target need not be Hilbert. -/
theorem exists_hilbert_lift_of_tendsto
    (L : H →L[ℝ] F) {M : ℝ} {w : ℕ → H} {y : F}
    (hBound : ∀ i, ‖w i‖ ≤ M)
    (hLim : Tendsto (fun i => L (w i)) atTop (𝓝 y)) :
    ∃ x : H, ‖x‖ ≤ M ∧ L x = y := by
  let J := InnerProductSpace.toDual ℝ H
  let U := hyperfilter ℕ
  let W (i : ℕ) : WeakDual ℝ H := (J (w i)).toWeakDual
  let B : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) M
  have hB : B ∈ Ultrafilter.map W U := by
    rw [Ultrafilter.mem_map]
    apply Filter.Eventually.of_forall
    intro i
    change (J (w i)).toWeakDual.toStrongDual ∈ closedBall (0 : StrongDual ℝ H) M
    rw [StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall, dist_zero_right, J.norm_map]
    exact hBound i
  obtain ⟨W₀, hW₀, hWeak⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) M).ultrafilter_le_nhds'
      (Ultrafilter.map W U) hB
  have hW : Tendsto W (U : Filter ℕ) (𝓝 W₀) := by
    rw [Ultrafilter.coe_map] at hWeak
    exact hWeak
  let x := J.symm W₀.toStrongDual
  have hx : ‖x‖ ≤ M := by
    change W₀.toStrongDual ∈ closedBall (0 : StrongDual ℝ H) M at hW₀
    change ‖J.symm W₀.toStrongDual‖ ≤ M
    rw [J.symm.norm_map]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hW₀
  refine ⟨x, hx, ?_⟩
  obtain ⟨g, _, hSep⟩ := exists_dual_vector'' ℝ (L x - y)
  let v := J.symm (g.comp L)
  have heval (a : H) : J a v = g (L a) := by
    change ⟪a, J.symm (g.comp L)⟫_ℝ = _
    calc
      _ = ⟪J.symm (g.comp L), a⟫_ℝ := real_inner_comm _ _
      _ = (g.comp L) a := InnerProductSpace.toDual_symm_apply
      _ = _ := rfl
  have hJx : J x = W₀.toStrongDual := J.apply_symm_apply _
  have hEvalWeak : Tendsto (fun i => W i v) (U : Filter ℕ) (𝓝 (W₀ v)) :=
    (WeakDual.eval_continuous (𝕜 := ℝ) v).continuousAt.tendsto.comp hW
  have hWi (i : ℕ) : W i v = g (L (w i)) := heval (w i)
  have hWlim : W₀ v = g (L x) := by
    change W₀.toStrongDual v = _
    rw [← hJx]
    exact heval x
  simp only [hWi, hWlim] at hEvalWeak
  have hEvalStrong : Tendsto (fun i => g (L (w i))) (U : Filter ℕ) (𝓝 (g y)) :=
    g.continuous.continuousAt.tendsto.comp (hLim.mono_left Nat.hyperfilter_le_atTop)
  have heq : g (L x) = g y := tendsto_nhds_unique hEvalWeak hEvalStrong
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  change g (L x - y) = ‖L x - y‖ at hSep
  rw [← hSep, map_sub, heq, sub_self]

/-- Continuous linear images of Hilbert-space closed balls are norm closed,
even when the linear map does not have closed range. -/
theorem isClosed_hilbert_image_closedBall (L : H →L[ℝ] F) (M : ℝ) :
    IsClosed (L '' closedBall (0 : H) M) := by
  apply IsSeqClosed.isClosed
  intro u y hu hy
  change ∀ i, ∃ a : H, a ∈ closedBall (0 : H) M ∧ L a = u i at hu
  choose w hw hL using hu
  have hLim : Tendsto (fun i => L (w i)) atTop (𝓝 y) := by
    rw [show (fun i => L (w i)) = u from funext hL]
    exact hy
  obtain ⟨x, hx, hImg⟩ := exists_hilbert_lift_of_tendsto L
    (fun i => by simpa only [Metric.mem_closedBall, dist_zero_right] using hw i) hLim
  exact ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx, hImg⟩

end Schauder.Analyticity
