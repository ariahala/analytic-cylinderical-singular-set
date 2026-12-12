import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffTruncatedGradient

namespace Schauder

open MeasureTheory Set
open scoped NNReal

/-- The short-time square-time gradient increment of a bounded cutoff source
is integrable, with norm integral bounded by twice the single-point bound. -/
theorem integrableOn_and_integral_norm_heatGradient_cutoffSource_shortTime_difference
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : Vec d → V} {M : ℝ≥0}
    (hF : AEStronglyMeasurable F volume) (hM : ∀ᵐ y ∂volume, ‖F y‖ ≤ (M : ℝ))
    (x x' e : Vec d) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let G (p : Vec d) (s : ℝ) :=
      (2 * s) • (∫ y, fderiv ℝ (heatKernel (s ^ 2)) (p - y) e • F y)
    let J := ∫ z : Vec d, ‖fderiv ℝ (heatKernel 1) z‖
    IntegrableOn (fun s => G x' s - G x s) (Ioc (0 : ℝ) δ) ∧
      (∫ s in Ioc (0 : ℝ) δ, ‖G x' s - G x s‖) ≤
        2 * (δ * (2 * (M : ℝ) * ‖e‖ * J)) := by
  let G (p : Vec d) (s : ℝ) :=
    (2 * s) • (∫ y, fderiv ℝ (heatKernel (s ^ 2)) (p - y) e • F y)
  let J := ∫ z : Vec d, ‖fderiv ℝ (heatKernel 1) z‖
  let C := δ * (2 * (M : ℝ) * ‖e‖ * J)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 δ)
  change Integrable (fun s => G x' s - G x s) μ ∧
    (∫ s, ‖G x' s - G x s‖ ∂μ) ≤ 2 * C
  have hx : Integrable (G x) μ ∧ (∫ s, ‖G x s‖ ∂μ) ≤ C :=
    integrableOn_and_integral_norm_heatGradient_cutoffSource_squareTime_truncated
      hF hM x e δ hδ₀.le hδ₁
  have hx' : Integrable (G x') μ ∧ (∫ s, ‖G x' s‖ ∂μ) ≤ C :=
    integrableOn_and_integral_norm_heatGradient_cutoffSource_squareTime_truncated
      hF hM x' e δ hδ₀.le hδ₁
  have hdiff : Integrable (fun s => G x' s - G x s) μ := hx'.1.sub hx.1
  refine ⟨hdiff, ?_⟩
  calc
    (∫ s, ‖G x' s - G x s‖ ∂μ) ≤ ∫ s, (‖G x' s‖ + ‖G x s‖) ∂μ :=
      integral_mono_ae hdiff.norm (hx'.1.norm.add hx.1.norm)
        (Filter.Eventually.of_forall fun s => norm_sub_le (G x' s) (G x s))
    _ = (∫ s, ‖G x' s‖ ∂μ) + (∫ s, ‖G x s‖ ∂μ) :=
      integral_add hx'.1.norm hx.1.norm
    _ ≤ C + C := add_le_add hx'.2 hx.2
    _ = 2 * C := (two_mul C).symm

end Schauder
