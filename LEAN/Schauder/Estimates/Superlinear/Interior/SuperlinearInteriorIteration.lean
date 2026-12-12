import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.Topology.MetricSpace.Holder

/-!
# The nested-radius absorption in Proposition 4.4
-/

namespace Schauder

open scoped NNReal

/-- A geometric iteration absorbs the larger-ball term in the interior estimate. The
constant depends only on the contraction coefficient and the gap exponent. An upper
bound for the norm of the individual truncation is used to discard the iterated
remainder and does not enter the estimate. -/
theorem exists_le_mul_rpow_of_le_mul_add {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (e : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℝ → ℝ} {r R F : ℝ}, r < R → 0 ≤ F →
      BddAbove (N '' Set.Icc r R) →
      (∀ t T, r ≤ t → t < T → T ≤ R → N t ≤ η * N T + F * (T - t) ^ (-e)) →
      N r ≤ C * F * (R - r) ^ (-e) := by
  obtain ⟨C, hC, h⟩ := TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add hη0 hη1 e
  refine ⟨C, hC, ?_⟩
  intro N r R F hr hF hbounded hstep
  have h' := h (A := F) (B := 0) hr hF le_rfl hbounded fun t T hrt htT hTR => by
    rw [add_zero]
    exact hstep t T hrt htT hTR
  simpa only [add_zero, mul_assoc] using h'

/-- Uniform bounds on balls centred in the set give a Hölder bound on the entire
set. Pairs separated by at least the local radius are controlled by the sup norm. -/
theorem holderOnWith_of_centered_balls {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] {s : Set X} {f : X → E} {α M H : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hsize : ∀ x ∈ s, ‖f x‖ ≤ M)
    (hlocal : ∀ x ∈ s, HolderOnWith H α f (Metric.ball x δ)) :
    HolderOnWith (H + 2 * M * (δ ^ (-(α : ℝ))).toNNReal) α f s := by
  lift δ to ℝ≥0 using hδ.le
  rw [← NNReal.coe_rpow, Real.toNNReal_coe]
  refine HolderOnWith.of_dist_lt_of_dist_le (δ := δ) hδ (fun x hx y _ hxy => ?_) ?_
  · have hyball : y ∈ Metric.ball x δ := Metric.mem_ball.mpr (by rwa [dist_comm])
    exact (hlocal x hx).dist_le (Metric.mem_ball_self hδ) hyball
  · intro x hx y hy
    rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hsize x hx) (hsize y hy))

end Schauder
