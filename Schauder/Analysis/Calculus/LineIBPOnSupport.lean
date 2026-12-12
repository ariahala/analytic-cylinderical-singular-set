import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace Schauder

open MeasureTheory Set

/-- Directional integration by parts with regularity of the vector field
required only on an open set containing the support of the scalar test. -/
theorem integral_smul_lineDeriv_eq_neg_fderiv_smul_of_tsupport_subset
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} {b db : E → F} {φ : E → ℝ} (v : E)
    (hb : ContinuousOn b Ω) (hdb : ContinuousOn db Ω)
    (hline : ∀ x ∈ Ω, HasLineDerivAt ℝ b (db x) x v)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    (∫ x, φ x • db x ∂μ) = -(∫ x, fderiv ℝ φ x v • b x ∂μ) := by
  let dφ (x : E) := fderiv ℝ φ x v
  have hdφ : Continuous dφ :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφs : tsupport dφ ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ v
  have hI {f : E → F} (hf : ContinuousOn f Ω) (hs : tsupport f ⊆ tsupport φ) :
      Integrable f μ :=
    (integrableOn_iff_integrable_of_support_subset ((subset_tsupport f).trans hs)).mp
      ((hf.mono hφΩ).integrableOn_compact hφc)
  have h₁ : Integrable (fun x => dφ x • b x) μ :=
    hI (hdφ.continuousOn.smul hb) ((tsupport_smul_subset_left dφ b).trans hdφs)
  have h₂ : Integrable (fun x => φ x • db x) μ :=
    hI (hφ.continuous.continuousOn.smul hdb) (tsupport_smul_subset_left φ db)
  have h₃ : Integrable (fun x => φ x • b x) μ :=
    hI (hφ.continuous.continuousOn.smul hb) (tsupport_smul_subset_left φ b)
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℝ) h₁ h₂ h₃
    (fun x _ => ((hφ.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt v)
    (fun x hx => hline x (hφΩ hx))

end Schauder
