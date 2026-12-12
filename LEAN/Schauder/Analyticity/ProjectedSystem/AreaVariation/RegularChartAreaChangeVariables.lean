import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartLinearJacobian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Change of variables for Euclidean charts with the Hausdorff area identity -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {N D : ℕ} {f : Vec N → Vec D} {Ω B : Set (Vec N)}

local notation "J" => fun x => regularChartJacobian (fderiv ℝ f x)
local notation "j" => fun x => ENNReal.ofReal (regularChartJacobian (fderiv ℝ f x))
local notation "ν" => Measure.withDensity (volume : Measure (Vec N)) j
local notation "H" => (hausdorffArea N : Measure (Vec D))

private theorem measurable_regularChartJacobian_fderiv (f : Vec N → Vec D) :
    Measurable fun x => ENNReal.ofReal (regularChartJacobian (fderiv ℝ f x)) :=
  ENNReal.measurable_ofReal.comp
    (continuous_regularChartJacobian.measurable.comp (measurable_fderiv ℝ f))

private theorem toReal_ofReal_regularChartJacobian (T : Vec N →L[ℝ] Vec D) :
    (ENNReal.ofReal (regularChartJacobian T)).toReal = regularChartJacobian T :=
  ENNReal.toReal_ofReal (Real.sqrt_nonneg _)

private theorem measurableEmbedding_regularChartDomRestrict
    (hB : MeasurableSet B) (hf : ContinuousOn f B) (hi : InjOn f B) :
    MeasurableEmbedding (B.domRestrict f) := by
  let : StandardBorelSpace B := hB.standardBorel
  exact (continuousOn_iff_continuous_domRestrict.mp hf).measurable.measurableEmbedding
    (injOn_iff_injective.mp hi)

private theorem map_comap_regularChartDomRestrict
    (hf : ContinuousOn f Ω) (hi : InjOn f Ω)
    (harea : ∀ S, MeasurableSet S → S ⊆ Ω → H (f '' S) = ν S)
    (hB : MeasurableSet B) (hBΩ : B ⊆ Ω) :
    (Measure.comap ((↑) : B → Vec N) ν).map (B.domRestrict f) = (H).restrict (f '' B) := by
  have he := measurableEmbedding_regularChartDomRestrict hB (hf.mono hBΩ) (hi.mono hBΩ)
  ext U hU
  rw [Measure.map_apply he.measurable hU, comap_subtype_coe_apply hB,
    Measure.restrict_apply hU]
  rw [← harea _ ((MeasurableEmbedding.subtype_coe hB).measurableSet_image.mpr
    (he.measurable hU)) ((Subtype.coe_image_subset _ _).trans hBΩ)]
  rw [image_image]
  change H (B.domRestrict f '' ((B.domRestrict f) ⁻¹' U)) = H (U ∩ f '' B)
  have hrange : range (B.domRestrict f) = f '' B := (image_eq_range f B).symm
  rw [image_preimage_eq_inter_range, hrange]

/-- The Jacobian-weighted source volume pushes forward to normalized
Hausdorff area on the image of every measurable subset of the chart domain. -/
theorem map_withDensity_regularChartJacobian_restrict_eq_hausdorffArea
    (hf : ContinuousOn f Ω) (hi : InjOn f Ω)
    (harea : ∀ S, MeasurableSet S → S ⊆ Ω → H (f '' S) = ν S)
    (hB : MeasurableSet B) (hBΩ : B ⊆ Ω) :
    ((ν).restrict B).map f = (H).restrict (f '' B) := by
  have hm : AEMeasurable f ((ν).restrict B) :=
    aemeasurable_restrict_of_measurable_subtype hB
      (continuousOn_iff_continuous_domRestrict.mp (hf.mono hBΩ)).measurable
  rw [← map_comap_subtype_coe hB ν] at hm ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hm measurable_subtype_coe.aemeasurable]
  exact map_comap_regularChartDomRestrict hf hi harea hB hBΩ

/-- Change of variables for nonnegative integrands on the chart image. -/
theorem lintegral_image_eq_lintegral_regularChartJacobian_mul
    (hf : ContinuousOn f Ω) (hi : InjOn f Ω)
    (harea : ∀ S, MeasurableSet S → S ⊆ Ω → H (f '' S) = ν S)
    (hB : MeasurableSet B) (hBΩ : B ⊆ Ω) (g : Vec D → ℝ≥0∞) :
    ∫⁻ y in f '' B, g y ∂H = ∫⁻ x in B, j x * g (f x) := by
  rw [← map_comap_regularChartDomRestrict hf hi harea hB hBΩ,
    (measurableEmbedding_regularChartDomRestrict hB (hf.mono hBΩ) (hi.mono hBΩ)).lintegral_map]
  change (∫⁻ x : B, (g ∘ f) x ∂Measure.comap ((↑) : B → Vec N) ν) = _
  rw [← (MeasurableEmbedding.subtype_coe hB).lintegral_map, map_comap_subtype_coe hB,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _
      (measurable_regularChartJacobian_fderiv f).aemeasurable _ hB
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bochner integrability on the image is equivalent to Jacobian-weighted
integrability in the chart. -/
theorem integrableOn_image_iff_integrableOn_regularChartJacobian_smul
    (hf : ContinuousOn f Ω) (hi : InjOn f Ω)
    (harea : ∀ S, MeasurableSet S → S ⊆ Ω → H (f '' S) = ν S)
    (hB : MeasurableSet B) (hBΩ : B ⊆ Ω) (g : Vec D → E) :
    IntegrableOn g (f '' B) H ↔ IntegrableOn (fun x => J x • g (f x)) B := by
  rw [IntegrableOn, ← map_comap_regularChartDomRestrict hf hi harea hB hBΩ,
    (measurableEmbedding_regularChartDomRestrict hB (hf.mono hBΩ) (hi.mono hBΩ)).integrable_map_iff]
  change Integrable ((g ∘ f) ∘ Subtype.val) (Measure.comap ((↑) : B → Vec N) ν) ↔ _
  rw [← (MeasurableEmbedding.subtype_coe hB).integrable_map_iff, map_comap_subtype_coe hB,
    restrict_withDensity hB,
    integrable_withDensity_iff_integrable_smul₀' (measurable_regularChartJacobian_fderiv f).aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply, toReal_ofReal_regularChartJacobian, IntegrableOn]

/-- Bochner change of variables with the Gram Jacobian for the chart. -/
theorem integral_image_eq_integral_regularChartJacobian_smul
    (hf : ContinuousOn f Ω) (hi : InjOn f Ω)
    (harea : ∀ S, MeasurableSet S → S ⊆ Ω → H (f '' S) = ν S)
    (hB : MeasurableSet B) (hBΩ : B ⊆ Ω) (g : Vec D → E) :
    ∫ y in f '' B, g y ∂H = ∫ x in B, J x • g (f x) := by
  rw [← map_comap_regularChartDomRestrict hf hi harea hB hBΩ,
    (measurableEmbedding_regularChartDomRestrict hB (hf.mono hBΩ) (hi.mono hBΩ)).integral_map]
  change (∫ x : B, (g ∘ f) x ∂Measure.comap ((↑) : B → Vec N) ν) = _
  rw [← (MeasurableEmbedding.subtype_coe hB).integral_map, map_comap_subtype_coe hB,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_regularChartJacobian_fderiv f)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hB]
  simp only [Function.comp_apply, toReal_ofReal_regularChartJacobian]

end

end Schauder.Analyticity
