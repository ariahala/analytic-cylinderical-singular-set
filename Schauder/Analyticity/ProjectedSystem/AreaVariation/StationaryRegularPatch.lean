import Schauder.Analyticity.ProjectedSystem.AreaVariation.StationaryRegularArea
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Localization of the stationary first variation on the actual support -/

namespace Schauder.Analyticity

open Set MeasureTheory

variable {N D : ℕ} {M : VarifoldMeasure D}

/-- A compactly supported ambient test whose support meets the regular locus only
in a chosen patch has zero first variation on that patch. -/
theorem IsMultiplicityOneStationary.firstVariation_regularPatch
    (hM : IsMultiplicityOneStationary N M) {V : Set (Vec D)}
    (hV : V ⊆ regularSet N (weight M).support) (X : Vec D → Vec D)
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (hloc : regularSet N (weight M).support ∩ tsupport X ⊆ V) :
    let f := fun x => LinearMap.trace ℝ (Vec D)
      (((fderiv ℝ X x).comp (tangentProjection (weight M).support x)).toLinearMap)
    IntegrableOn f V (hausdorffArea N) ∧ (∫ x in V, f x ∂(hausdorffArea N)) = 0 := by
  intro f
  obtain ⟨h_int,h_zero⟩ := hM.firstVariation_regularArea X hX hc
  refine ⟨h_int.mono_set hV,?_⟩
  have hsame : (∫ x in regularSet N (weight M).support, f x ∂(hausdorffArea N)) =
      ∫ x in V, f x ∂(hausdorffArea N) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_regularSet N (weight M).isClosed_support.measurableSet) hV
    intro x hx
    have hout : x ∉ tsupport X := fun h => hx.2 (hloc ⟨hx.1,h⟩)
    simp [f, fderiv_of_notMem_tsupport ℝ hout]
  exact hsame.symm.trans h_zero

end Schauder.Analyticity
