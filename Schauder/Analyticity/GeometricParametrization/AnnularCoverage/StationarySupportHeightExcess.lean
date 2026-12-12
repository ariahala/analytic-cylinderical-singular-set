import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryBallMassMonotonicity
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySupportBallMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryHeightExcessSupportDistance

/-! # One-sided height control for stationary multiplicity-one supports -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set
open scoped ENNReal

variable {N D : ℕ} {M : VarifoldMeasure D}

/-- Every ball centered at a support point has mass at least that of an
`N`-dimensional Euclidean ball of the same radius. -/
theorem IsMultiplicityOneStationary.volumeUnitBall_mul_pow_le_real_ball
    (hM : IsMultiplicityOneStationary N M) {x : Vec D}
    (hx : x ∈ (weight M).support) {δ : ℝ} (hδ : 0 < δ) :
    (volume : Measure (Vec N)).real (ball 0 1) * δ ^ N ≤ (weight M).real (ball x δ) :=
  hM.volumeUnitBall_mul_pow_le_real_ball_of_mem_support
    (fun c => hM.monotoneOn_normalizedBallMass c) hx hδ

/-- Small height excess forces each interior support point to have a
comparison point within the specified distance. -/
theorem IsMultiplicityOneStationary.exists_near_mem_of_heightExcessSq_lt
    (hM : IsMultiplicityOneStationary N M) {K : Set (Vec D)} (hK : K.Nonempty)
    {c x : Vec D} {r δ : ℝ} (hx : x ∈ ball c (r / 2))
    (hxSupport : x ∈ (weight M).support) (hδ : 0 < δ) (hδr : δ ≤ r / 2)
    (hExcess : heightExcessSq N (weight M) K c r <
      volume (ball (0 : Vec N) 1) * ENNReal.ofReal δ ^ (N + 2) /
        ENNReal.ofReal r ^ (N + 2)) :
    ∃ y ∈ K, dist x y < 2 * δ :=
  exists_near_mem_of_heightExcessSq_lt_of_ballMass hK hx hδr
    (hM.volumeUnitBall_mul_pow_le_real_ball hxSupport hδ) hδ.le hExcess

end Schauder.Analyticity
