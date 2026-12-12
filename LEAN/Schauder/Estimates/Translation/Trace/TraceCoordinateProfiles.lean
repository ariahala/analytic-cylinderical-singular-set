import Schauder.Estimates.Translation.Trace.TraceDerivativeKernelSupport
import Schauder.Estimates.Translation.Trace.TraceRadialConvolutionFDeriv
import Schauder.Estimates.Translation.Trace.TraceTangentialConvolutionDerivative

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open MeasureTheory Set Filter
open scoped NNReal Topology

noncomputable section

/-- Differentiating in a cylinder coordinate changes the scaled profile
by its radial or tangential kernel derivative. -/
def traceCoordinateKernel {n : ℕ} (j : ℕ) (i : Fin (n + 1))
    (ψ : Vec n → ℝ) : Vec n → ℝ :=
  Fin.cases (traceScaleKernel j ψ)
    (fun a => traceTangentKernel (tangentDir a).2 ψ) i

/-- Each successive coordinate derivative keeps the original profile support. -/
theorem traceCoordinateKernel_properties {n : ℕ} (j : ℕ) (i : Fin (n + 1))
    {ψ : Vec n → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ENat)) ψ)
    (hS : tsupport ψ ⊆ Metric.closedBall (0 : Vec n) 1) :
    ContDiff ℝ (↑(⊤ : ENat)) (traceCoordinateKernel j i ψ) ∧
      tsupport (traceCoordinateKernel j i ψ) ⊆ Metric.closedBall (0 : Vec n) 1 ∧
      ((j = 0 ∨ (∫ x, ψ x) = 0) → (∫ x, traceCoordinateKernel j i ψ x) = 0) := by
  have hc : HasCompactSupport ψ :=
    (isCompact_closedBall (0 : Vec n) 1).of_isClosed_subset isClosed_closure hS
  refine Fin.cases ?_ (fun a => ?_) i
  · have h := traceScaleKernel_properties hψ hc j
    refine ⟨h.1, (tsupport_traceDerivativeKernels_subset ψ j 0).1.trans hS, ?_⟩
    intro hzero
    change (∫ x, traceScaleKernel j ψ x) = 0
    rw [h.2.2]
    rcases hzero with h₀ | h₀
    · simp [h₀]
    · simp [h₀]
  · have h := traceTangentKernel_properties hψ hc (tangentDir a).2
    exact ⟨h.1, (tsupport_traceDerivativeKernels_subset ψ j (tangentDir a).2).2.trans hS,
      fun _ => h.2.2⟩

/-- The scaled convolution as a function of both cylinder variables. -/
def traceProfileConvolution {n : ℕ} (j : ℕ) (ψ : Vec n → ℝ)
    (F : Vec n → E) (p : Point n) : E :=
  ∫ t, scaledTraceProfile j ψ p.1 (p.2 - t) • F t

/-- The derivative of a trace-profile convolution in a cylinder coordinate. -/
theorem dirDeriv_traceProfileConvolution_coord {n : ℕ}
    (j : ℕ) (i : Fin (n + 1)) {ψ : Vec n → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ENat)) ψ)
    (hS : tsupport ψ ⊆ Metric.closedBall (0 : Vec n) 1)
    {H α : ℝ≥0} (hα : 0 < α) {F : Vec n → E} (hF : HolderWith H α F)
    {p : Point n} (hp₀ : 0 < p.1) (hp₁ : p.1 < 1) :
    dirDeriv (coordDir n i) (traceProfileConvolution j ψ F) p =
      traceProfileConvolution (j + 1) (traceCoordinateKernel j i ψ) F p := by
  obtain ⟨r, y⟩ := p
  refine Fin.cases ?_ (fun a => ?_) i
  · exact fderiv_scaledTraceProfile_convolution_apply_radial j hψ zero_le_one hS
      hα hF hp₀ hp₁ y
  · exact fderiv_scaledTraceProfile_convolution_apply_tangential j hψ zero_le_one hS
      hα hF hp₀ hp₁ y (tangentDir a).2

end

end Schauder
