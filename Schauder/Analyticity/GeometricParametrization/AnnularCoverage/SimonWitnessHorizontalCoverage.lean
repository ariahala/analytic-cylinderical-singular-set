import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessReverseCoverage
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessControlledBase

/-! # The horizontal witness at the nearest-stratum scale -/

namespace Schauder.Analyticity

open Set

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Rotation back to the original spine preserves squared Euclidean length. -/
theorem norm_sq_spineRotation_add (L : Vec n →L[ℝ] Vec d) (p : Vec d × Vec n) :
    ‖(spineRotation L p).1‖ ^ 2 + ‖(spineRotation L p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simpa only [inverseSpineRotation_spineRotation] using
    (norm_sq_inverseSpineRotation_add L (spineRotation L p)).symm

/-- At the nearest-stratum scale, a small normal graph covering the aligned
solid gives a point of the horizontal witness on its smaller radial and axial
core. The height bound and the horizontal parametrization use the same graph. -/
theorem RescaledSimonAnnulus.mem_horizontal_witness_of_aligned_midSphere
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
    ∃ q : ℝ × Γ × Vec n, 7 / 8 ≤ q.1 ∧ q.1 ≤ 1 ∧ ‖q.2.2‖ ≤ 1 ∧
      X = o + ρ • unitAnnulusHorizontalGraph
        (witnessHorizontalHeight (witnessRotatedGraphError (spineRotationCLM L) Θ w)) q := by
  let a := inverseSpineRotation L (X - o)
  let E := witnessRotatedGraphError (spineRotationCLM L) Θ w
  have ha : a ∈ (fun x => inverseSpineRotation L (x - o)) '' S := ⟨X, hX, rfl⟩
  obtain ⟨_, p, hpW, hpGraph, hpAx, hpUpper, _⟩ := hw.midSphere_preimage hρ hΘ ha hRad hAx
  change ‖a.1‖ = ρ at hRad
  change a.2 = 0 at hAx
  have hSolid : a ∈ annularSolid ρ := by
    change ρ / 2 < ‖a.1‖ ∧ ‖a.1‖ < 2 * ρ ∧ ‖a.2‖ < 2 * ρ
    rw [hRad, hAx, norm_zero]
    exact ⟨by linarith only [hρ], by linarith only [hρ], by linarith only [hρ]⟩
  have hpSolid : ρ • rescaledSimonGraph Θ w p ∈ annularSolid ρ := hpGraph.symm ▸ hSolid
  have hpHeight := hHeight p hpW hpSolid
  have hpRegion := hw.mem_controlledRegion_of_graph_mem_annularSolid hρ hΘ hpW hpHeight hpSolid
  let v := rescaledSimonGraph Θ w p
  have hv : ‖v.1‖ = 1 := by
    have hvScaled : ‖ρ • v.1‖ = ρ := (congrArg (fun z : Vec d × Vec n => ‖z.1‖) hpGraph).trans hRad
    rw [norm_smul, Real.norm_of_nonneg hρ.le] at hvScaled
    exact mul_left_cancel₀ hρ.ne' (hvScaled.trans (mul_one ρ).symm)
  have hpLower : (7 : ℝ) / 8 ≤ p.1 := by
    have hRadial := (hw.radial_bounds_of_scaledGraph_norm hρ hΘ hpW).1
    rw [hpGraph, hRad, div_self hρ.ne'] at hRadial
    linarith only [hRadial, hpHeight]
  have hRot := norm_sq_spineRotation_add L v
  have hvAx : v.2 = 0 := hpAx
  rw [hv, hvAx, norm_zero] at hRot
  have hAxBound : ‖(spineRotation L v).2‖ ≤ 1 :=
    (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      (by linarith only [hRot, sq_nonneg ‖(spineRotation L v).1‖])
  have hPhys : witnessPhysicalGraph E p = spineRotation L v :=
    (model_add_witnessRotatedGraphError (spineRotationCLM L) Θ w p).trans (spineRotationCLM_apply L _)
  let q : ℝ × Γ × Vec n := (p.1, p.2.1, (witnessPhysicalGraph E p).2)
  have hReparam : spineRotation L v = unitAnnulusHorizontalGraph (witnessHorizontalHeight E) q :=
    hPhys.symm.trans (witnessPhysicalGraph_eq_horizontal hax hpRegion)
  refine ⟨q, hpLower, hpUpper, by simpa only [q, hPhys] using hAxBound, ?_⟩
  apply sub_eq_iff_eq_add'.mp
  calc
    X - o = spineRotation L a := (spineRotation_inverseSpineRotation L _).symm
    _ = ρ • spineRotation L v := by
      rw [← hpGraph, ← spineRotationCLM_apply, map_smul, spineRotationCLM_apply]
    _ = ρ • unitAnnulusHorizontalGraph (witnessHorizontalHeight E) q := by rw [hReparam]

end

end Schauder.Analyticity
