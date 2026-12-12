import Schauder.Analyticity.Foundations.ModelCone.Varifold

/-! # From small height excess to nearby points of the comparison set -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal

variable {N D : ℕ} {μ : Measure (Vec D)} {K : Set (Vec D)} {c x : Vec D}

/-- A mass lower bound on the ball about `x` transfers a lower bound
for its distance from the comparison set to the normalized height excess. -/
theorem heightExcessSq_ge_of_ballMass_and_infDist_ge {r δ : ℝ}
    (hx : x ∈ ball c (r / 2)) (hδ : δ ≤ r / 2)
    (hMass : volume (ball (0 : Vec N) 1) * ENNReal.ofReal δ ^ N ≤ μ (ball x δ))
    (hDist : 2 * δ ≤ infDist x K) :
    volume (ball (0 : Vec N) 1) * ENNReal.ofReal δ ^ (N + 2) /
      ENNReal.ofReal r ^ (N + 2) ≤ heightExcessSq N μ K c r := by
  have hsub : ball x δ ⊆ ball c r := ball_subset_ball' (by
    have hxc : dist x c < r / 2 := hx
    linarith)
  have hPoint (y : Vec D) (hy : y ∈ ball x δ) :
      ENNReal.ofReal δ ^ 2 ≤ infEDist y K ^ 2 := by
    have hyx : dist x y < δ := by simpa only [Metric.mem_ball, dist_comm] using hy
    have hyD : δ ≤ infDist y K := by
      linarith only [hDist, hyx, infDist_le_infDist_add_dist (x := x) (y := y) (s := K)]
    have hED : ENNReal.ofReal δ ≤ infEDist y K :=
      (ENNReal.ofReal_le_ofReal hyD).trans ENNReal.ofReal_toReal_le
    exact pow_le_pow_left' hED 2
  have hL : volume (ball (0 : Vec N) 1) * ENNReal.ofReal δ ^ (N + 2) ≤
      ∫⁻ y in ball c r, infEDist y K ^ 2 ∂μ := by
    calc
      _ = ENNReal.ofReal δ ^ 2 * (volume (ball (0 : Vec N) 1) * ENNReal.ofReal δ ^ N) := by
        rw [pow_add]
        ac_rfl
      _ ≤ ENNReal.ofReal δ ^ 2 * μ (ball x δ) := mul_le_mul_right hMass _
      _ = ∫⁻ _ in ball x δ, ENNReal.ofReal δ ^ 2 ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in ball x δ, infEDist y K ^ 2 ∂μ :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono hPoint)
      _ ≤ ∫⁻ y in ball c r, infEDist y K ^ 2 ∂μ := lintegral_mono_set hsub
  unfold heightExcessSq
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left hL _

/-- A strict upper bound on the height excess produces an actual
comparison point within distance `2δ` of an interior point with a mass lower bound. -/
theorem exists_near_mem_of_heightExcessSq_lt_of_ballMass {r δ : ℝ}
    (hK : K.Nonempty) (hx : x ∈ ball c (r / 2)) (hδ : δ ≤ r / 2)
    (hMass : (volume : Measure (Vec N)).real (ball 0 1) * δ ^ N ≤ μ.real (ball x δ))
    (hδ₀ : 0 ≤ δ)
    (hExcess : heightExcessSq N μ K c r <
      volume (ball (0 : Vec N) 1) * ENNReal.ofReal δ ^ (N + 2) /
        ENNReal.ofReal r ^ (N + 2)) :
    ∃ y ∈ K, dist x y < 2 * δ := by
  have hMass' : volume (ball (0 : Vec N) 1) * ENNReal.ofReal δ ^ N ≤ μ (ball x δ) := by
    have hFinite : volume (ball (0 : Vec N) 1) ≠ ⊤ := (measure_ball_lt_top (μ := volume)).ne
    simpa only [Measure.real, ENNReal.ofReal_mul (show 0 ≤ (volume (ball (0 : Vec N) 1)).toReal
      from ENNReal.toReal_nonneg), ENNReal.ofReal_toReal hFinite, ENNReal.ofReal_pow hδ₀] using
      (ENNReal.ofReal_le_ofReal hMass).trans ENNReal.ofReal_toReal_le
  apply (infDist_lt_iff hK).mp
  exact lt_of_not_ge (fun h => hExcess.not_ge (heightExcessSq_ge_of_ballMass_and_infDist_ge hx hδ hMass' h))

end Schauder.Analyticity
