import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessRescaledGraph
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalParametrization
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessRotation
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessGraphBounds

/-! # The physical image of a horizontal witness chart -/

namespace Schauder.Analyticity

open Metric Set
noncomputable section
variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Parametrization in the physical axial variable on a centered unit annulus. -/
def unitAnnulusHorizontalGraph (h : ℝ × Γ × Vec n → Vec d) (p : ℝ × Γ × Vec n) : Vec d × Vec n :=
  (p.1 • p.2.1.val + h p, p.2.2)

/-- The horizontal parametrization describes the same patch of the rescaled
Simon graph after rotating back to the original axes. Translation and dilation
then send its image into the surface, regularly on Simon's smaller solid. -/
def IsHorizontalSimonPatch (A : LinkAtlas l Γ) (Θ : Γ → Vec d) (L : Vec n →L[ℝ] Vec d)
    (o : Vec d × Vec n) (S Reg : Set (Vec d × Vec n)) (ρ bound : ℝ)
    (h : ℝ × Γ × Vec n → Vec d) : Prop :=
  let H := unitAnnulusHorizontalGraph h
  let align := fun x => inverseSpineRotation L (x - o)
  InjOn H (witnessParameterRegion Γ n 2) ∧
    (∀ p ∈ witnessParameterRegion Γ n 2, o + ρ • H p ∈ S ∧
      (align (o + ρ • H p) ∈ annularSolid ρ → o + ρ • H p ∈ Reg)) ∧
    ∃ W w, RescaledSimonAnnulus A Θ (align '' S) (align '' Reg) ρ bound W w ∧
      H '' witnessParameterRegion Γ n 2 =
        ((fun p => spineRotation L (rescaledSimonGraph Θ w p)) '' witnessParameterRegion Γ n 3) ∩
        {x | ‖x.2‖ < 2}

/-- Axial inversion preserves the actual image, injectivity and membership
in the original support and regular set supplied by the comparison witness. -/
theorem RescaledSimonAnnulus.isHorizontalSimonPatch {Θ : Γ → Vec d} {L : Vec n →L[ℝ] Vec d}
    {o : Vec d × Vec n} {S Reg : Set (Vec d × Vec n)} {ρ bound : ℝ} {W w}
    (hw : RescaledSimonAnnulus A Θ ((fun x => inverseSpineRotation L (x - o)) '' S)
      ((fun x => inverseSpineRotation L (x - o)) '' Reg) ρ bound W w)
    {C : AnnularChartCover A}
    (hax : WitnessAxialSmall C (fun p => (witnessRotatedGraphError (spineRotationCLM L) Θ w p).2)) :
    IsHorizontalSimonPatch A Θ L o S Reg ρ bound
      (witnessHorizontalHeight (witnessRotatedGraphError (spineRotationCLM L) Θ w)) := by
  let E := witnessRotatedGraphError (spineRotationCLM L) Θ w
  let P := witnessPhysicalGraph E
  let H := witnessHorizontalGraph E
  let align := fun x => inverseSpineRotation L (x - o)
  have he (p) : P p = spineRotation L (rescaledSimonGraph Θ w p) := by
    exact (model_add_witnessRotatedGraphError (spineRotationCLM L) Θ w p).trans (spineRotationCLM_apply L _)
  have hrot : Function.Injective (spineRotation L) :=
    Function.LeftInverse.injective (inverseSpineRotation_spineRotation L)
  have hinv : Function.Injective (inverseSpineRotation L) :=
    Function.LeftInverse.injective (spineRotation_inverseSpineRotation L)
  have halign : Function.Injective align := fun _ _ h => sub_left_inj.mp (hinv h)
  have hmem (p) (hp : p ∈ witnessParameterRegion Γ n 3) : p ∈ W :=
    hw.mem_of_unit_bounds hp.1.1 hp.1.2 hp.2.le
  have hinj : InjOn P (witnessParameterRegion Γ n 3) := by
    intro p hp q hq heq
    exact hw.injOn (hmem _ hp) (hmem _ hq) (hrot ((he p).symm.trans (heq.trans (he q))))
  have him := witnessHorizontalGraph_image hax
  change H '' _ = (P '' _) ∩ _ at him
  refine ⟨witnessHorizontalGraph_injOn hax hinj, ?_, W, w, hw, ?_⟩
  · intro p hp
    obtain ⟨q, hq, hqp⟩ := (him ▸ mem_image_of_mem H hp).1
    have hscale : ρ • rescaledSimonGraph Θ w q = align (o + ρ • H p) := by
      change _ = inverseSpineRotation L ((o + ρ • H p) - o)
      rw [add_sub_cancel_left, ← hqp, he q]
      rw [← inverseSpineRotationCLM_apply, map_smul, inverseSpineRotationCLM_apply, inverseSpineRotation_spineRotation]
    have ha : align (o + ρ • H p) ∈ align '' S := hw.image_subset ⟨q, hmem _ hq, hscale⟩
    obtain ⟨x, hx, heq⟩ := ha
    refine ⟨halign heq ▸ hx, fun hsolid => ?_⟩
    obtain ⟨x', hx', heq'⟩ := hw.reg ⟨⟨x, hx, heq⟩, hsolid⟩
    exact halign heq' ▸ hx'
  · exact him.trans (by rw [show P = (fun p => spineRotation L (rescaledSimonGraph Θ w p)) from funext he])

end
end Schauder.Analyticity
