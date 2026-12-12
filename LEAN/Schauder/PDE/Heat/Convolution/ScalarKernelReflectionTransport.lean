import Schauder.PDE.Heat.Convolution.BoundedSourceKernelIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory

namespace Schauder

theorem integrable_reflected_scalarKernel_and_integral_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (x : E) (K : E → ℝ) (hK : Integrable K μ) :
    Integrable (fun y : E => K (x - y)) μ ∧
      (∫ y, ‖K (x - y)‖ ∂μ) = ∫ y, ‖K y‖ ∂μ := by
  have hneg : MeasurePreserving (fun y : E => -y) μ μ := by
    refine ⟨continuous_neg.measurable, ?_⟩
    first
    | exact μ.map_neg_eq_self
    | simp
  have hpres : MeasurePreserving (fun y : E => x + -y) μ μ :=
    (measurePreserving_add_left μ x).comp hneg
  let e : E ≃ₜ E :=
    { toFun := fun y => x + -y
      invFun := fun y => x + -y
      left_inv := by
        intro y
        change x + -(x + -y) = y
        abel
      right_inv := by
        intro y
        change x + -(x + -y) = y
        abel
      continuous_toFun := continuous_const.add continuous_neg
      continuous_invFun := continuous_const.add continuous_neg }
  have he : MeasurableEmbedding (fun y : E => x + -y) :=
    e.toMeasurableEquiv.measurableEmbedding
  simp only [sub_eq_add_neg]
  exact ⟨hpres.integrable_comp_of_integrable hK,
    hpres.integral_comp he (fun y => ‖K y‖)⟩

end Schauder
