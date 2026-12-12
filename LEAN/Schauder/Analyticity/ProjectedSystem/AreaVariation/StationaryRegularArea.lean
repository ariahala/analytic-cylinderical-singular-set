import Schauder.Analyticity.Foundations.ModelCone.RegularTangentProjection

/-! # Multiplicity-one stationarity as a Hausdorff-area identity on the smooth locus -/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff

variable {D : ℕ}

/-- The weight of the regular multiplicity-one varifold is the normalized
Hausdorff area on the regular set, using the a.e. measurable tangent-plane lift. -/
theorem weight_surfaceVarifold_of_aemeasurable (N : ℕ) (S : Set (Vec D))
    (h : AEMeasurable (tangentProjection S) ((hausdorffArea N).restrict (regularSet N S))) :
    weight (surfaceVarifold N S) = (hausdorffArea N).restrict (regularSet N S) := by
  let μ := (hausdorffArea N).restrict (regularSet N S)
  let T := fun x => (x,tangentProjection S x)
  have hT : AEMeasurable T μ := aemeasurable_id.prodMk h
  change (μ.map T).map Prod.fst = μ
  exact (measurable_fst.aemeasurable.map_map_of_aemeasurable hT).trans Measure.map_id

/-- Testing the stationary varifold against an ambient field is integration
of its tangential divergence over the actual regular set of its support. -/
theorem IsMultiplicityOneStationary.firstVariation_regularArea_of_aemeasurable
    {N : ℕ} {M : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M)
    (h : AEMeasurable (tangentProjection (weight M).support)
      ((hausdorffArea N).restrict (regularSet N (weight M).support)))
    (X : Vec D → Vec D) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    let S := (weight M).support
    let f := fun x => LinearMap.trace ℝ (Vec D) (((fderiv ℝ X x).comp (tangentProjection S x)).toLinearMap)
    IntegrableOn f (regularSet N S) (hausdorffArea N) ∧
      (∫ x in regularSet N S, f x ∂(hausdorffArea N)) = 0 := by
  intro S f
  let μ := (hausdorffArea N).restrict (regularSet N S)
  let T := fun x => (x,tangentProjection S x)
  let div := fun z : Vec D × PlaneMatrix D => LinearMap.trace ℝ (Vec D) (((fderiv ℝ X z.1).comp z.2).toLinearMap)
  have hT : AEMeasurable T μ := aemeasurable_id.prodMk h
  have hpush : M = μ.map T := hM.2.1
  have hstat : Integrable div M ∧ (∫ z, div z ∂M) = 0 := hM.2.2 X hX hc
  rw [hpush] at hstat
  exact ⟨hstat.1.comp_aemeasurable hT,(integral_map hT hstat.1.aestronglyMeasurable).symm.trans hstat.2⟩

/-- The weight of a multiplicity-one stationary varifold is the normalized
Hausdorff area restricted to its regular locus. -/
theorem IsMultiplicityOneStationary.weight_eq_regularArea
    {N : ℕ} {M : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M) :
    weight M = (hausdorffArea N).restrict (regularSet N (weight M).support) :=
  (congrArg weight hM.2.1).trans (weight_surfaceVarifold_of_aemeasurable N _
    (aemeasurable_tangentProjection_restrict_regularSet N (weight M).isClosed_support))

/-- The multiplicity-one stationary surface satisfies the regular-locus first
variation for every allowed ambient test vector field. -/
theorem IsMultiplicityOneStationary.firstVariation_regularArea
    {N : ℕ} {M : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M)
    (X : Vec D → Vec D) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    let S := (weight M).support
    let f := fun x => LinearMap.trace ℝ (Vec D) (((fderiv ℝ X x).comp (tangentProjection S x)).toLinearMap)
    IntegrableOn f (regularSet N S) (hausdorffArea N) ∧
      (∫ x in regularSet N S, f x ∂(hausdorffArea N)) = 0 :=
  hM.firstVariation_regularArea_of_aemeasurable
    (aemeasurable_tangentProjection_restrict_regularSet N (weight M).isClosed_support) X hX hc

end Schauder.Analyticity
