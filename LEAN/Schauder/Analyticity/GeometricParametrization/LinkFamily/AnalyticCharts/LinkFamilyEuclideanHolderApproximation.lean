import Schauder.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Topology.MetricSpace.Holder

/-! # Smooth approximations of bounded Euclidean Hölder data -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped Convolution ContDiff NNReal Pointwise Topology

/-- A bounded Hölder field with support in a closed Euclidean ball admits
smooth approximants with the same supremum and Hölder bounds. Every
approximant is supported in the same ball enlarged by a prescribed positive
margin. Convergence is uniform on the whole coordinate space. -/
theorem exists_smooth_support_subset_holderWith_tendstoUniformly {l d : ℕ}
    {f : Vec l → Vec d} {H α M : ℝ≥0} (hα : 0 < α) (hf : HolderWith H α f)
    (hM : ∀ x, ‖f x‖ ≤ M) {c : Vec l} {r margin : ℝ} (hmargin : 0 < margin)
    (hs : tsupport f ⊆ closedBall c r) :
    ∃ g : ℕ → Vec l → Vec d,
      (∀ n, ContDiff ℝ ∞ (g n)) ∧
      (∀ n, tsupport (g n) ⊆ closedBall c (r + margin)) ∧
      (∀ n, HolderWith H α (g n)) ∧ (∀ n x, ‖g n x‖ ≤ M) ∧
      TendstoUniformly g f atTop := by
  let ρ (n : ℕ) : ContDiffBump (0 : Vec l) := ContDiffBump.shrinking hmargin n
  let g (n : ℕ) : Vec l → Vec d := (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hfc := hf.continuous hα
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ n).contDiff_normed hfc.locallyIntegrable
  · intro n x hx
    have hb : (ρ n).rOut ≤ margin := by
      rw [ContDiffBump.rOut_shrinking]
      exact div_le_self hmargin.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have hx' := (ρ n).tsupport_normed_convolution_subset (μ := volume) (g := f) hx
    rcases hx' with ⟨a, ha, b, hb', rfl⟩
    rw [mem_closedBall] at ha ⊢
    calc
      dist (a + b) c = dist (a + b) (0 + c) := by rw [zero_add]
      _ ≤ dist a 0 + dist b c := dist_add_add_le _ _ _ _
      _ ≤ margin + r := add_le_add (ha.trans hb) (mem_closedBall.mp (hs hb'))
      _ = r + margin := add_comm _ _
  · intro n
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun x _ y _ => ?_
    exact ContDiffBump.dist_normed_convolution_le_of_dist_sub_le (μ := volume) hfc (ρ n)
      (x := x) (y := y) fun t => by
        simpa only [dist_sub_right] using hf.dist_le (x - t) (y - t)
  · exact fun n x => (ρ n).norm_normed_convolution_le hM x
  · exact ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) (ρ := ρ)
      (ContDiffBump.tendsto_rOut_shrinking hmargin) (hf.uniformContinuous hα)

end Schauder.Analyticity
