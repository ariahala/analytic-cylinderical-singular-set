import Schauder.PDE.Heat.Convolution.HeatSourceConvolutionBound

open Set Filter MeasureTheory
open scoped NNReal Interval BigOperators

namespace Schauder

theorem integrable_and_norm_integral_smul_le_of_ae_bound {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {K : X → ℝ} {S : X → F} {M : ℝ} (hK : Integrable K μ) (hS : AEStronglyMeasurable S μ) (hM : ∀ᵐ z ∂μ, ‖S z‖ ≤ M) : Integrable (fun z => K z • S z) μ ∧ ‖∫ z, K z • S z ∂μ‖ ≤ (∫ z, ‖K z‖ ∂μ) * M := by
  have hmeas : AEStronglyMeasurable (fun z => K z • S z) μ :=
    hK.aestronglyMeasurable.smul hS
  have hbound : ∀ᵐ z ∂μ, ‖K z • S z‖ ≤ M * ‖K z‖ :=
    hM.mono fun z hz => by
      rw [norm_smul]
      calc
        ‖K z‖ * ‖S z‖ ≤ ‖K z‖ * M :=
          mul_le_mul_of_nonneg_left hz (norm_nonneg _)
        _ = M * ‖K z‖ := mul_comm _ _
  have hInt : Integrable (fun z => K z • S z) μ :=
    Integrable.mono' (hK.norm.const_mul M) hmeas hbound
  refine ⟨hInt, ?_⟩
  calc
    ‖∫ z, K z • S z ∂μ‖ ≤ ∫ z, ‖K z • S z‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, M * ‖K z‖ ∂μ :=
      integral_mono_ae hInt.norm (hK.norm.const_mul M) hbound
    _ = M * ∫ z, ‖K z‖ ∂μ := by rw [integral_const_mul]
    _ = (∫ z, ‖K z‖ ∂μ) * M := mul_comm _ _

end Schauder
