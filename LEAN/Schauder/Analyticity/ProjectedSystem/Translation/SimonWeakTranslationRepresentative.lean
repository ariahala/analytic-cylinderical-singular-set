import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationTrial

/-! # Base representatives from the coordinate terms of the weak mixed norm -/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ENNReal NNReal

variable {n : ℕ} {R : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuousOn_of_cylHolder_weighted {α : ℝ≥0} (hα : 0 < α)
    (a : ℕ) {f : Point n → E} (hf : cylHolder α R (fun p => p.1 ^ a • f p) < ⊤) :
    ContinuousOn f (cylinder n R) := by
  have hc := (uniformContinuousOn_of_cylHolder hα hf).continuousOn
  exact (((continuous_fst.pow a).continuousOn.inv₀ fun p (hp : p ∈ cylinder n R) =>
    pow_ne_zero a hp.1.1.ne').smul hc).congr fun p hp =>
      (inv_smul_smul₀ (pow_ne_zero a hp.1.1.ne') (f p)).symm

private theorem continuousOn_of_simonBaseCoordinates {g : Point n → Point n →L[ℝ] E}
    (h : ∀ j, ContinuousOn (fun p => g p (coordDir n j)) (cylinder n R)) :
    ContinuousOn g (cylinder n R) := by
  let C (j : Fin (n+1)) := ContinuousLinearMap.smulRightL ℝ (Point n) E (simonBaseCoordinate n j)
  have hc : ContinuousOn (fun p => ∑ j, C j (g p (coordDir n j))) (cylinder n R) :=
    continuousOn_finsetSum _ fun j _ => (C j).continuous.comp_continuousOn (h j)
  refine hc.congr fun p _ => ContinuousLinearMap.ext fun v => ?_
  change g p v = (∑ j, C j (g p (coordDir n j))) v
  calc
    _ = g p (∑ j, simonBaseCoordinate n j v • coordDir n j) :=
      congrArg (g p) (sum_simonBaseCoordinate_smul_coordDir v).symm
    _ = _ := by simp [C, sum_apply]

/-- Finite Hölder norms for all entries of the weighted weak first and second
base derivative give a representative in the mixed-space carrier. No bound on
the undifferentiated field is needed, in particular for translations. The
weights specialize to `(0,1)` for the height and center and `(1,2)` for the label. -/
theorem exists_weakBaseTwoJet_of_weighted_coordinates {α : ℝ≥0} (hα : 0 < α)
    (a b : ℕ) {u : Point n → E} {g : Point n → Point n →L[ℝ] E}
    {h : Point n → Point n →L[ℝ] Point n →L[ℝ] E}
    (hg : TauCeti.HasWeakFDerivOn volume (cylinderOpens n R) u g)
    (hh : TauCeti.HasWeakFDerivOn volume (cylinderOpens n R) g h)
    (hgB : ∀ i, cylHolder α R (fun p => p.1 ^ a • g p (coordDir n i)) < ⊤)
    (hhB : ∀ i j, cylHolder α R (fun p => p.1 ^ b • h p (coordDir n i) (coordDir n j)) < ⊤) :
    ∃ v : Point n → E, HasContinuousWeakBaseTwoJet v R ∧ u =ᵐ[volume.restrict (cylinder n R)] v :=
  exists_hasContinuousWeakBaseTwoJet_of_weak_fderiv hg hh
    (continuousOn_of_simonBaseCoordinates fun i => continuousOn_of_cylHolder_weighted hα a (hgB i))
    (continuousOn_of_simonBaseCoordinates fun i => continuousOn_of_simonBaseCoordinates fun j =>
      continuousOn_of_cylHolder_weighted hα b (hhB i j))

end Schauder.Analyticity
