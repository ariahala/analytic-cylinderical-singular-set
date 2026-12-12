import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonData
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySupportHeightExcess

/-! # Height control near the center of the Simon comparison annulus -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set
open scoped ENNReal

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d + n)}
variable {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ}

/-- At an actual Simon center, the excess on the radius-`6ρ` ball controls
support points in the radius-`3ρ` ball. The smallness threshold uses the
fixed ratio `(ρ/16)/(6ρ) = 1/96`. -/
theorem SimonData.exists_comparisonPoint_of_small_annularExcess
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    {y : Vec n} (hy : y ∈ ball 0 τ) {ρ : ℝ} (hρ : 0 < ρ) (hρτ : ρ < τ / 16)
    (hSmall : ENNReal.ofReal (C * ε * (6 * ρ) ^ σ) ^ 2 <
      volume (ball (0 : Vec (k + n)) 1) * ENNReal.ofReal ((1 : ℝ) / 96) ^ (k + n + 2)) :
    let p := (splitCoords d n).symm (Φ y, y)
    ∀ x ∈ ball p (3 * ρ), x ∈ (weight M).support →
      ∃ z, z - p ∈ cylinderAt chart Φ b y ∧ dist x z < ρ / 8 := by
  intro p x hx hxSupport
  let K : Set (Vec (d + n)) := {z | z - p ∈ cylinderAt chart Φ b y}
  have hK : K.Nonempty := by
    refine ⟨p, ?_⟩
    change p - p ∈ cylinderAt chart Φ b y
    rw [sub_self]
    change splitCoords d n 0 ∈ centeredCylinder (fderiv ℝ Φ y) (chart.height (b y)).val
    rw [map_zero]
    refine ⟨0, ⟨mem_insert _ _, mem_univ _⟩, ?_⟩
    simp [spineRotation]
  have hR : 0 < 6 * ρ := by positivity
  have hRτ : 6 * ρ < τ := by linarith
  have hδ : 0 < ρ / 16 := by positivity
  have hδR : ρ / 16 ≤ (6 * ρ) / 2 := by linarith
  have hHalf : (6 * ρ) / 2 = 3 * ρ := by ring
  have hx' : x ∈ ball p ((6 * ρ) / 2) := by rwa [hHalf]
  have hRatio : (ρ / 16) / (6 * ρ) = (1 : ℝ) / 96 := by
    apply (div_eq_iff hR.ne').2
    ring
  have hScale :
      ENNReal.ofReal (ρ / 16) ^ (k + n + 2) / ENNReal.ofReal (6 * ρ) ^ (k + n + 2) =
        ENNReal.ofReal ((1 : ℝ) / 96) ^ (k + n + 2) := by
    rw [← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_div_of_pos (pow_pos hR _), ← div_pow, hRatio,
      ENNReal.ofReal_pow (by norm_num : 0 ≤ (1 : ℝ) / 96)]
  have hThreshold :
      volume (ball (0 : Vec (k + n)) 1) * ENNReal.ofReal (ρ / 16) ^ (k + n + 2) /
          ENNReal.ofReal (6 * ρ) ^ (k + n + 2) =
        volume (ball (0 : Vec (k + n)) 1) * ENNReal.ofReal ((1 : ℝ) / 96) ^ (k + n + 2) := by
    rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, hScale]
  have hExcess : heightExcessSq (k + n) (weight M) K p (6 * ρ) <
      volume (ball (0 : Vec (k + n)) 1) * ENNReal.ofReal (ρ / 16) ^ (k + n + 2) /
        ENNReal.ofReal (6 * ρ) ^ (k + n + 2) := by
    rw [hThreshold]
    exact (hS.excess_decay y hy (6 * ρ) hR hRτ).trans_lt hSmall
  simpa only [K, mem_ofPred_eq, show 2 * (ρ / 16) = ρ / 8 by ring] using
    hM.exists_near_mem_of_heightExcessSq_lt hK hx' hxSupport hδ hδR hExcess

end Schauder.Analyticity
