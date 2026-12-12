import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationHolderLimit
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationNorms

/-! Cylinder Hölder bounds for pointwise limits along an arbitrary nontrivial filter. -/

namespace Schauder.Analyticity

open Filter Set
open scoped ENNReal NNReal Topology

/-- A common cylinder Hölder bound passes to a pointwise limit on that
cylinder, including both the supremum and seminorm at the same constant. -/
theorem cylHolder_le_of_eventually_le_of_pointwise_tendsto {ι E : Type*}
    [NormedAddCommGroup E] {n : ℕ} (L : Filter ι) [NeBot L]
    (α : ℝ≥0) (R : ℝ) {u : ι → Point n → E} {v : Point n → E} {B : ℝ≥0∞}
    (huv : ∀ p ∈ cylinder n R, Tendsto (fun i => u i p) L (𝓝 (v p)))
    (hB : ∀ᶠ i in L, cylHolder α R (u i) ≤ B) :
    cylHolder α R v ≤ B := by
  classical
  let restrict (f : Point n → E) (p : Point n) := if p ∈ cylinder n R then f p else 0
  have hNorm (f : Point n → E) : cylHolder α R (restrict f) = cylHolder α R f :=
    cylHolder_congr α R (fun p hp => if_pos hp)
  have hLim : Tendsto (fun i => restrict (u i)) L (𝓝[Set.univ] (restrict v)) := by
    rw [nhdsWithin_univ]
    apply tendsto_pi_nhds.2
    intro p
    by_cases hp : p ∈ cylinder n R
    · simpa only [restrict, if_pos hp] using huv p hp
    · simp only [restrict, if_neg hp, tendsto_const_nhds]
  have hLower : LowerSemicontinuousWithinAt (fun f : Point n → E => cylHolder α R f)
      Set.univ (restrict v) :=
    lowerSemicontinuousWithinAt_cylHolder_of_pointwise α R
      (fun p _ => (continuous_apply p).continuousAt.continuousWithinAt)
  by_contra! h
  have h' : B < cylHolder α R (restrict v) := by rwa [hNorm]
  have hUpper : ∀ᶠ i in L, cylHolder α R (restrict (u i)) ≤ B :=
    hB.mono fun i hi => (hNorm (u i)).trans_le hi
  obtain ⟨i, hi, hi'⟩ := ((hLim.eventually (hLower B h')).and hUpper).exists
  exact hi.not_ge hi'

end Schauder.Analyticity
