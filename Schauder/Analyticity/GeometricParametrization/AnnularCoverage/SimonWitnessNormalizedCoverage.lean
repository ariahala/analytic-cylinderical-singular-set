import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessHorizontalCoverage
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessSpineTilt

/-! # The nearest-stratum preimage on the normalized annular base -/

namespace Schauder.Analyticity

open Metric Set

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- At the nearest-stratum scale the horizontal axial coordinate is bounded
by the tilt of the spine. The same witness determines the height and the
horizontal preimage. -/
theorem RescaledSimonAnnulus.mem_horizontal_witness_of_aligned_midSphere_with_axial_le_tilt
    {Θ : Γ → Vec d} {L : Vec n →L[ℝ] Vec d} {o X : Vec d × Vec n}
    {S Reg : Set (Vec d × Vec n)} {ρ B : ℝ} {W : Set (ℝ × Γ × Vec n)}
    {w : ℝ × Γ × Vec n → Vec d}
    (hw : RescaledSimonAnnulus A Θ ((fun x => inverseSpineRotation L (x - o)) '' S)
      ((fun x => inverseSpineRotation L (x - o)) '' Reg) ρ B W w)
    {C : AnnularChartCover A}
    (hax : WitnessAxialSmall C (fun p => (witnessRotatedGraphError (spineRotationCLM L) Θ w p).2))
    (hρ : 0 < ρ) (hΘ : ∀ θ, ‖Θ θ‖ = 1)
    (hHeight : ∀ p ∈ W, ρ • rescaledSimonGraph Θ w p ∈ annularSolid ρ → ‖w p‖ ≤ 1 / 8)
    (hX : X ∈ S) (hRad : ‖(inverseSpineRotation L (X - o)).1‖ = ρ)
    (hAx : (inverseSpineRotation L (X - o)).2 = 0) :
    ∃ q : ℝ × Γ × Vec n, 7 / 8 ≤ q.1 ∧ q.1 ≤ 1 ∧ ‖q.2.2‖ ≤ ‖L‖ ∧
      X = o + ρ • unitAnnulusHorizontalGraph
        (witnessHorizontalHeight (witnessRotatedGraphError (spineRotationCLM L) Θ w)) q := by
  obtain ⟨q, hLower, hUpper, _, hPoint⟩ :=
    hw.mem_horizontal_witness_of_aligned_midSphere hax hρ hΘ hHeight hX hRad hAx
  have hAxialEq : (X - o).2 = ρ • q.2.2 :=
    congrArg Prod.snd (sub_eq_iff_eq_add'.mpr hPoint)
  have hTilt := norm_spineRotation_snd_le_mul_of_snd_eq_zero L
    (inverseSpineRotation L (X - o)) hAx
  rw [spineRotation_inverseSpineRotation, hRad, hAxialEq, norm_smul,
    Real.norm_of_nonneg hρ.le, mul_comm ‖L‖ ρ] at hTilt
  exact ⟨q, hLower, hUpper, le_of_mul_le_mul_left hTilt hρ, hPoint⟩

/-- A small spine tilt puts the horizontal preimage in the open base of the
normalized annulus, with a uniform radial and axial margin. -/
theorem RescaledSimonAnnulus.mem_horizontal_witness_of_aligned_midSphere_in_normalizedBase
    {Θ : Γ → Vec d} {L : Vec n →L[ℝ] Vec d} {o X : Vec d × Vec n}
    {S Reg : Set (Vec d × Vec n)} {ρ B : ℝ} {W : Set (ℝ × Γ × Vec n)}
    {w : ℝ × Γ × Vec n → Vec d}
    (hw : RescaledSimonAnnulus A Θ ((fun x => inverseSpineRotation L (x - o)) '' S)
      ((fun x => inverseSpineRotation L (x - o)) '' Reg) ρ B W w)
    {C : AnnularChartCover A}
    (hax : WitnessAxialSmall C (fun p => (witnessRotatedGraphError (spineRotationCLM L) Θ w p).2))
    (hρ : 0 < ρ) (hΘ : ∀ θ, ‖Θ θ‖ = 1)
    (hHeight : ∀ p ∈ W, ρ • rescaledSimonGraph Θ w p ∈ annularSolid ρ → ‖w p‖ ≤ 1 / 8)
    (hX : X ∈ S) (hRad : ‖(inverseSpineRotation L (X - o)).1‖ = ρ)
    (hAx : (inverseSpineRotation L (X - o)).2 = 0) (hTilt : ‖L‖ ≤ 1 / 4) :
    ∃ q : ℝ × Γ × Vec n,
      q.1 ∈ Icc (7 / 8) 1 ∧ ‖q.2.2‖ ≤ 1 / 4 ∧
      (q.1, q.2.2) ∈ Ioo (3 / 4 : ℝ) (3 / 2) ×ˢ ball (0 : Vec n) (1 / 2) ∧
      X = o + ρ • unitAnnulusHorizontalGraph
        (witnessHorizontalHeight (witnessRotatedGraphError (spineRotationCLM L) Θ w)) q := by
  obtain ⟨q, hLower, hUpper, hAxial, hPoint⟩ :=
    hw.mem_horizontal_witness_of_aligned_midSphere_with_axial_le_tilt hax hρ hΘ hHeight hX hRad hAx
  have hAxialBound := hAxial.trans hTilt
  have hBase : (q.1, q.2.2) ∈ Ioo (3 / 4 : ℝ) (3 / 2) ×ˢ ball (0 : Vec n) (1 / 2) := by
    refine ⟨⟨by linarith only [hLower], by linarith only [hUpper]⟩, ?_⟩
    exact mem_ball_zero_iff.mpr (hAxialBound.trans_lt (by norm_num))
  exact ⟨q, ⟨hLower, hUpper⟩, hAxialBound, hBase, hPoint⟩

end Schauder.Analyticity
