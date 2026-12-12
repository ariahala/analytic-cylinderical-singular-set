import Schauder.Estimates.Translation.Trace.TraceScaleDerivatives
import Schauder.Estimates.Translation.Trace.ScaledTraceProfileConvolutionDerivative

open Set Filter MeasureTheory
open scoped NNReal Interval BigOperators

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem traceMollify_eq_scaledTraceProfile_zero_integral
    {n : ℕ} (φ : ContDiffBump (0 : Vec n)) (F : Vec n → E)
    {r : ℝ} (hr : 0 < r) (y : Vec n) :
    traceMollify φ F (r, y) =
      ∫ t : Vec n, scaledTraceProfile 0 (φ.normed volume) r (y - t) • F t := by
  rw [traceMollify_eq_convolution φ F hr y, ← MeasureTheory.convolution_flip]
  change (∫ t : Vec n, traceMollifyKernel φ r (y - t) • F t) = _
  simp_rw [scaledTraceProfile_zero_eq_traceMollifyKernel]

end Schauder
