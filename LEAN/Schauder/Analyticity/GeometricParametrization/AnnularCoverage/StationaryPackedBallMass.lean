import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonNearbyModelPatchMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySupportHeightExcess

/-! # Lower mass bounds from a finite packing of rescaled support balls -/

namespace Schauder.Analyticity

open Function MeasureTheory Metric Set
open scoped BigOperators ENNReal

variable {D N : ℕ} {M : VarifoldMeasure D}

/-- A ball containing a rescaled support point with margin `s` has at
least the Euclidean `N`-volume of a ball of radius `s`. -/
theorem IsMultiplicityOneStationary.volumeUnitBall_mul_pow_le_real_blowup_ball_of_near_support
    (hM : IsMultiplicityOneStationary N M) (p z : Vec D) {ρ r s : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) {x : Vec D} (hx : x ∈ (weight M).support)
    (hDist : dist (ρ⁻¹ • (x-p)) z ≤ r-s) :
    (volume : Measure (Vec N)).real (ball 0 1) * s ^ N ≤
      (weight (blowup N M p ρ)).real (ball z r) := by
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  let ω := (volume : Measure (Vec N)).real (ball 0 1)
  have hEq : x - (p + ρ • z) = ρ • (ρ⁻¹ • (x-p) - z) := by
    rw [smul_sub, smul_inv_smul₀ hρ.ne', sub_add_eq_sub_sub]
  have hDist' : dist x (p + ρ • z) ≤ ρ*(r-s) := by
    rw [dist_eq_norm, hEq, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hDist) hρ.le
  have hSub : ball x (ρ*s) ⊆ ball (p + ρ • z) (ρ*r) :=
    ball_subset_ball' (by linarith only [hDist'])
  have hLow : ω * (ρ*s) ^ N ≤ (weight M).real (ball (p + ρ • z) (ρ*r)) :=
    (hM.volumeUnitBall_mul_pow_le_real_ball_of_mem_support hM.monotoneOn_normalizedBallMass hx
      (mul_pos hρ hs)).trans (measureReal_mono hSub measure_ball_lt_top.ne)
  change ω * s ^ N ≤ (weight (blowup N M p ρ) (ball z r)).toReal
  rw [weight_blowup_ball N M p z r hρ, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hLow (inv_nonneg.mpr (pow_nonneg hρ.le N)))
  change ω * s ^ N ≤ (ρ ^ N)⁻¹ * (ω * (ρ*s) ^ N)
  rw [mul_pow]
  apply le_of_eq
  field_simp [hρ.ne']

/-- Lower bounds from a finite family of disjoint balls can be added in the
rescaled set containing them, using a nearby actual support point per ball. -/
theorem IsMultiplicityOneStationary.sum_packedBallMass_le_real_blowup
    (hM : IsMultiplicityOneStationary N M) (p : Vec D) {ρ : ℝ} (hρ : 0 < ρ)
    {I : Type*} [Fintype I] (z : I → Vec D) (r s : I → ℝ)
    (hDisj : Pairwise (Disjoint on fun i => ball (z i) (r i))) {E : Set (Vec D)}
    (hE : weight (blowup N M p ρ) E ≠ ⊤) (hSub : ∀ i, ball (z i) (r i) ⊆ E)
    (hs : ∀ i, 0 < s i)
    (hNear : ∀ i, ∃ x ∈ (weight M).support, dist (ρ⁻¹ • (x-p)) (z i) ≤ r i - s i) :
    (∑ i, (volume : Measure (Vec N)).real (ball 0 1) * (s i) ^ N) ≤
      (weight (blowup N M p ρ)).real E := by
  let ν := weight (blowup N M p ρ)
  have hMass (i : I) : (volume : Measure (Vec N)).real (ball 0 1) * (s i) ^ N ≤
      ν.real (ball (z i) (r i)) := by
    obtain ⟨x,hx,hDist⟩ := hNear i
    exact hM.volumeUnitBall_mul_pow_le_real_blowup_ball_of_near_support p (z i) hρ (hs i) hx hDist
  have hFin (i : I) : ν (ball (z i) (r i)) ≠ ⊤ :=
    ne_top_of_le_ne_top hE (measure_mono (hSub i))
  have hSum := measureReal_iUnion_fintype (μ := ν) hDisj (fun _ => measurableSet_ball) hFin
  calc
    _ ≤ ∑ i, ν.real (ball (z i) (r i)) := Finset.sum_le_sum fun i _ => hMass i
    _ = ν.real (⋃ i, ball (z i) (r i)) := hSum.symm
    _ ≤ ν.real E := measureReal_mono (iUnion_subset hSub) hE

end Schauder.Analyticity
