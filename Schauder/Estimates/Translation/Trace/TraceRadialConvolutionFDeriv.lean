import Schauder.Estimates.Translation.Trace.ScaledTraceProfileConvolutionDerivative
import Schauder.Estimates.Translation.Trace.TraceDerivativeKernel

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open Set MeasureTheory
open scoped NNReal

/-- Evaluating the joint derivative of a scaled profile convolution in the
radial direction raises the scaling order and replaces the profile. -/
theorem fderiv_scaledTraceProfile_convolution_apply_radial
    {n : ℕ} (j : ℕ) {ψ : Vec n → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ENat)) ψ)
    {R : ℝ} (hR : 0 ≤ R) (hsupp : tsupport ψ ⊆ Metric.closedBall (0 : Vec n) R)
    {H α : ℝ≥0} (hα : 0 < α) {F : Vec n → E} (hF : HolderWith H α F)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (y : Vec n) :
    fderiv ℝ (fun q : ℝ × Vec n =>
        ∫ t : Vec n, scaledTraceProfile j ψ q.1 (q.2 - t) • F t) (r, y) (1, 0) =
      ∫ t : Vec n, scaledTraceProfile (j + 1) (traceScaleKernel j ψ) r (y - t) • F t := by
  let K := fun q : ℝ × Vec n => scaledTraceProfile j ψ q.1 q.2
  let S := Ioo (0 : ℝ) 1 ×ˢ (univ : Set (Vec n))
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hmem (x : Vec n) : (r, x) ∈ S := ⟨⟨hr, hr₁⟩, mem_univ x⟩
  have hK₁ : ContDiffOn ℝ 1 K S :=
    (scaledTraceProfile_smooth_uniform_support j hψ hR hsupp).1.of_le (by simp)
  have hpoint (x : Vec n) : fderiv ℝ K (r, x) (1, 0) =
      scaledTraceProfile (j + 1) (traceScaleKernel j ψ) r x := by
    have hKdiff := (hK₁.contDiffAt (hS.mem_nhds (hmem x))).differentiableAt_one
    have hSlice := hKdiff.hasFDerivAt.comp r (hasFDerivAt_prodMk_left (𝕜 := ℝ) r x)
    have heval := hSlice.hasDerivAt.deriv
    change deriv (fun s => scaledTraceProfile j ψ s x) r =
      fderiv ℝ K (r, x) (1, 0) at heval
    exact heval.symm.trans
      (deriv_scaledTraceProfile j hr x (hψ.differentiable (by simp)).differentiableAt)
  calc
    _ = ∫ t : Vec n, (fderiv ℝ K (r, y - t) (1, 0)) • F t :=
      fderiv_scaledTraceProfile_convolution_apply j hψ hR hsupp hα hF hr hr₁ y 1 0
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t =>
      congrArg (fun c : ℝ => c • F t) (hpoint (y - t)))

end Schauder
