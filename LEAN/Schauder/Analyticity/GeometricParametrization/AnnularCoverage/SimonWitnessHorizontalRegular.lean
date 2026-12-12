import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalGeometry

/-! # Regular points on the inner annulus of the horizontal witness -/

namespace Schauder.Analyticity

open Metric Set

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- An aligned graph point above the inner radial interval and the axial two-ball
lies in the regular portion of the comparison annulus after scaling. -/
theorem RescaledSimonAnnulus.regular_of_inner_bounds
    {Θ : Γ → Vec d} {S Reg : Set (Vec d × Vec n)} {ρ E : ℝ}
    {W : Set (ℝ × Γ × Vec n)} {w : ℝ × Γ × Vec n → Vec d}
    (h : RescaledSimonAnnulus A Θ S Reg ρ E W w) (hρ : 0 < ρ) (hE : E ≤ 1 / 8)
    (θ : Γ) (hunit : ‖Θ θ‖ = 1) {t : ℝ} {z : Vec n}
    (ht : t ∈ Icc (3 / 4) (3 / 2)) (hz : ‖z‖ < 2) :
    ρ • rescaledSimonGraph Θ w (t, θ, z) ∈ annularSolid ρ ∩ Reg := by
  have ht₁ : 1 / 3 < t := by linarith only [ht.1]
  have ht₂ : t < 3 := by linarith only [ht.2]
  have hz' : ‖z‖ < 3 := by linarith only [hz]
  have hw : ‖w (t, θ, z)‖ ≤ E := by
    obtain ⟨i, q, hq, rfl⟩ := (annularChartCover A).covers θ
    exact (h.chart_bound i (t, q, z) ht₁ ht₂ (ball_subset_closedBall hq) hz').1
  have hrad : ‖t • Θ θ‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith only [ht₁]), hunit, mul_one]
  have hlo := norm_le_add_norm_add (t • Θ θ) (w (t, θ, z))
  have hhi := norm_add_le (t • Θ θ) (w (t, θ, z))
  rw [hrad] at hlo hhi
  have hsolid : ρ • rescaledSimonGraph Θ w (t, θ, z) ∈ annularSolid ρ := by
    change ρ / 2 < ‖ρ • (t • Θ θ + w (t, θ, z))‖ ∧
      ‖ρ • (t • Θ θ + w (t, θ, z))‖ < 2 * ρ ∧ ‖ρ • z‖ < 2 * ρ
    simp only [norm_smul, Real.norm_of_nonneg hρ.le]
    rw [div_eq_mul_inv, mul_comm 2 ρ]
    exact ⟨mul_lt_mul_of_pos_left (by linarith only [ht.1, hw, hE, hlo]) hρ,
      mul_lt_mul_of_pos_left (by linarith only [ht.2, hw, hE, hhi]) hρ,
      mul_lt_mul_of_pos_left hz hρ⟩
  exact ⟨hsolid, h.reg ⟨h.image_subset ⟨_, h.mem_of_unit_bounds ht₁ ht₂ hz'.le, rfl⟩, hsolid⟩⟩

/-- The physical closed unit ball pulls back inside the aligned axial two-ball. -/
theorem witnessAxialInverse_norm_lt_two {C : AnnularChartCover A}
    {G : ℝ × Γ × Vec n → Vec n} (h : WitnessAxialSmall C G)
    {t : ℝ} (ht : t ∈ Ioo (1 / 3) 3) (θ : Γ) {y : Vec n} (hy : ‖y‖ ≤ 1) :
    ‖witnessAxialInverse G (t, θ, y)‖ < 2 := by
  let z := witnessAxialInverse G (t, θ, y)
  obtain ⟨hz, he⟩ := witnessAxialInverse_spec h ht θ (show ‖y‖ < 2 by linarith only [hy])
  have hG : ‖G (t, θ, z)‖ ≤ 1 / 2 := by
    obtain ⟨i, q, hq, rfl⟩ := C.covers θ
    exact (h i (t, q, z) ht (ball_subset_closedBall hq) hz).2.1
  have hb := norm_le_add_norm_add z (G (t, θ, z))
  change z + G (t, θ, z) = y at he
  rw [he] at hb
  change ‖z‖ < 2
  linarith only [hb, hy, hG]

/-- The horizontal graph over the inner unit annulus lies in the original regular set. -/
theorem RescaledSimonAnnulus.horizontal_regular_of_inner_bounds
    {Θ : Γ → Vec d} {L : Vec n →L[ℝ] Vec d} {o : Vec d × Vec n}
    {S Reg : Set (Vec d × Vec n)} {ρ bound : ℝ} {W w} {C : AnnularChartCover A}
    (hw : RescaledSimonAnnulus A Θ ((fun x => inverseSpineRotation L (x - o)) '' S)
      ((fun x => inverseSpineRotation L (x - o)) '' Reg) ρ bound W w)
    (hax : WitnessAxialSmall C (fun p => (witnessRotatedGraphError (spineRotationCLM L) Θ w p).2))
    (hρ : 0 < ρ) (hb : bound ≤ 1 / 8) (hunit : ∀ θ, ‖Θ θ‖ = 1)
    {p : ℝ × Γ × Vec n} (ht : p.1 ∈ Icc (3 / 4) (3 / 2)) (hy : ‖p.2.2‖ ≤ 1) :
    o + ρ • unitAnnulusHorizontalGraph
      (witnessHorizontalHeight (witnessRotatedGraphError (spineRotationCLM L) Θ w)) p ∈ Reg := by
  let E := witnessRotatedGraphError (spineRotationCLM L) Θ w
  let z := witnessAxialInverse (fun q => (E q).2) p
  have ht' : p.1 ∈ Ioo (1 / 3) 3 := ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hp : p ∈ witnessParameterRegion Γ n 2 := ⟨ht', by linarith only [hy]⟩
  have hz : ‖z‖ < 2 := witnessAxialInverse_norm_lt_two hax ht' p.2.1 hy
  have he : witnessHorizontalGraph E p = spineRotation L (rescaledSimonGraph Θ w (p.1, p.2.1, z)) :=
    (witnessHorizontalGraph_eq_physical hax hp).trans
      ((model_add_witnessRotatedGraphError (spineRotationCLM L) Θ w _).trans (spineRotationCLM_apply L _))
  apply ((hw.isHorizontalSimonPatch hax).2.1 p hp).2
  change inverseSpineRotation L ((o + ρ • witnessHorizontalGraph E p) - o) ∈ annularSolid ρ
  rw [add_sub_cancel_left, he, ← inverseSpineRotationCLM_apply, map_smul,
    inverseSpineRotationCLM_apply, inverseSpineRotation_spineRotation]
  exact (hw.regular_of_inner_bounds hρ hb p.2.1 (hunit _) ht hz).1

end

end Schauder.Analyticity
