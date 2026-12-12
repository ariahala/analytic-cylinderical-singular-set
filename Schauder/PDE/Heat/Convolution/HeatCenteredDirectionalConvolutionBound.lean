import Schauder.PDE.Heat.Kernel.HeatThirdDirectionalMomentScaling

open Set Filter MeasureTheory
open scoped NNReal Interval BigOperators

namespace Schauder

theorem norm_integral_centered_directional_convolution_le_moment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} {α : ℝ} {H : ℝ≥0} (q : E)
    (K : E → (E →L[ℝ] ℝ)) (A : E → E)
    (hK : Continuous K) (hA : Continuous A)
    (hHolder : ∀ x y : E, ‖A x - A y‖ ≤ (H : ℝ) * ‖x - y‖ ^ α)
    (hMoment : Integrable (fun x : E => ‖K (q - x)‖ * ‖q - x‖ ^ α) μ) :
    ‖∫ x, K (q - x) (A x - A q) ∂μ‖ ≤
      (H : ℝ) * ∫ x, ‖K (q - x)‖ * ‖q - x‖ ^ α ∂μ := by
  have hbound (x : E) :
      ‖K (q - x) (A x - A q)‖ ≤
        (H : ℝ) * (‖K (q - x)‖ * ‖q - x‖ ^ α) := by
    calc
      ‖K (q - x) (A x - A q)‖ ≤
          ‖K (q - x)‖ * ‖A x - A q‖ := (K (q - x)).le_opNorm _
      _ ≤ ‖K (q - x)‖ * ((H : ℝ) * ‖x - q‖ ^ α) :=
        mul_le_mul_of_nonneg_left (hHolder x q) (norm_nonneg _)
      _ = (H : ℝ) * (‖K (q - x)‖ * ‖q - x‖ ^ α) := by
        rw [norm_sub_rev, mul_left_comm]
  have hmajorant :
      Integrable (fun x : E => (H : ℝ) * (‖K (q - x)‖ * ‖q - x‖ ^ α)) μ :=
    hMoment.const_mul (H : ℝ)
  calc
    ‖∫ x, K (q - x) (A x - A q) ∂μ‖ ≤
        ∫ x, (H : ℝ) * (‖K (q - x)‖ * ‖q - x‖ ^ α) ∂μ :=
      MeasureTheory.norm_integral_le_of_norm_le hmajorant
        (Filter.Eventually.of_forall hbound)
    _ = (H : ℝ) * ∫ x, ‖K (q - x)‖ * ‖q - x‖ ^ α ∂μ := by
      rw [integral_const_mul]

end Schauder
