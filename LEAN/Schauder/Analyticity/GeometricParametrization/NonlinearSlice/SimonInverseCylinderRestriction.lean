import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessSpineMetric
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalization

/-! # Exact coordinate restriction for the inverse of the Simon slice -/

namespace Schauder.Analyticity

open Metric Set

variable {d n : ℕ}

/-- The smaller product box lies inside the full Euclidean ball of half
the manuscript radius. -/
theorem dist_zero_lt_half_of_splitCoords_mem_quarter_box
    {ρ : ℝ} (hρ : 0 < ρ) {X : Vec (d+n)}
    (hX : splitCoords d n X ∈ box d n (ρ / 4)) : dist X 0 < ρ / 2 := by
  let p := splitCoords d n X
  have hp₁ : ‖p.1‖ < ρ / 4 := mem_ball_zero_iff.mp hX.1
  have hp₂ : ‖p.2‖ < ρ / 4 := mem_ball_zero_iff.mp hX.2
  apply (sq_lt_sq₀ dist_nonneg (by positivity : 0 ≤ ρ / 2)).mp
  rw [dist_sq_splitCoords (d := d) (n := n) X 0, map_zero, Prod.fst_zero, Prod.snd_zero,
    sub_zero, sub_zero]
  have h₁ := (sq_lt_sq₀ (norm_nonneg p.1) (by positivity : 0 ≤ ρ / 4)).mpr hp₁
  have h₂ := (sq_lt_sq₀ (norm_nonneg p.2) (by positivity : 0 ≤ ρ / 4)).mpr hp₂
  change ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < (ρ / 2)^2
  nlinarith only [h₁, h₂, sq_nonneg ρ]

variable {l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)}
variable {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {σ τ K ε : ℝ} {bounds : ℕ → ℝ → ℝ}

/-- Simon's density-stratum graph contains the origin at positive radius. -/
theorem SimonData.zero_mem_densityStratum
    (hs : SimonData chart M Φ b σ τ K ε bounds) (hτ : 0 < τ) :
    0 ∈ densityStratum (k+n) M (surfaceVarifold (k+n) (modelCylinder Γ n)) := by
  have hGraph : (0 : Vec d × Vec n) ∈ stratumGraph Φ (2 * τ) := by
    refine ⟨0, mem_ball_self (by positivity), ?_⟩
    change (Φ 0, (0 : Vec n)) = 0
    rw [hs.graph_zero]
    rfl
  rw [← hs.density_graph] at hGraph
  obtain ⟨z, hz, hz0⟩ := hGraph.1
  have he : z = 0 := (splitCoords d n).injective (hz0.trans (map_zero _).symm)
  exact he ▸ hz

/-- At the nearest stratum rescaling of a point in the quarter box, the
origin is a competitor, so the positive scale is less than half the radius. -/
theorem SimonData.nearestScale_lt_half_of_mem_quarter_box
    (hs : SimonData chart M Φ b σ τ K ε bounds) (hτ : 0 < τ)
    {ρ : ℝ} (hρ : 0 < ρ) {X : Vec (d+n)} (hX : splitCoords d n X ∈ box d n (ρ / 4))
    {c : Point n} (hScale : c.1 = dist X ((splitCoords d n).symm (Φ c.2, c.2)))
    (hMin : IsMinOn (dist X)
      (densityStratum (k+n) M (surfaceVarifold (k+n) (modelCylinder Γ n)))
      ((splitCoords d n).symm (Φ c.2, c.2))) : c.1 < ρ / 2 := by
  rw [hScale]
  exact ((isMinOn_iff.mp hMin) 0 (hs.zero_mem_densityStratum hτ)).trans_lt
    (dist_zero_lt_half_of_splitCoords_mem_quarter_box hρ hX)

/-- The inverse point in the normalized base ball gives a point in the
specified physical cylinder. Its spine coordinate is the observed spine
coordinate of the represented support point. -/
theorem spineRescale_mem_cylinder_of_inverse_representation
    {ρ : ℝ} (hρ : 0 < ρ) {X : Vec (d+n)} (hX : splitCoords d n X ∈ box d n (ρ / 4))
    {c e : Point n} (hc : 0 < c.1) (hcSmall : c.1 < ρ / 2)
    (he : e ∈ ball ((1,0) : Point n) (1/8)) {a : Vec d}
    (hRep : splitCoords d n X = (Φ c.2,c.2) + c.1 • (a,e.2)) :
    spineRescale c.2 c.1 e ∈ cylinder n ρ ∧
      (spineRescale c.2 c.1 e).2 = (splitCoords d n X).2 := by
  have hAxial := congrArg Prod.snd hRep
  change (splitCoords d n X).2 = c.2 + c.1 • e.2 at hAxial
  have hNear : dist e.1 (1 : ℝ) < 1 / 8 :=
    (le_max_left _ _).trans_lt (mem_ball.mp he)
  rw [Real.dist_eq, abs_lt] at hNear
  have he₀ : 0 < e.1 := by linarith only [hNear.1]
  have he₂ : e.1 < 2 := by linarith only [hNear.2]
  have hRad : c.1 * e.1 < ρ := by
    calc
      _ < c.1 * 2 := mul_lt_mul_of_pos_left he₂ hc
      _ < ρ := by linarith only [hcSmall]
  refine ⟨⟨⟨mul_pos hc he₀, hRad⟩, ?_⟩, hAxial.symm⟩
  change c.2 + c.1 • e.2 ∈ ball 0 ρ
  rw [← hAxial]
  exact ball_subset_ball (show ρ / 4 ≤ ρ by linarith only [hρ]) hX.2

end Schauder.Analyticity
