import Schauder.Estimates.Translation.Trace.TraceScaleDerivatives
import Schauder.Estimates.Translation.Trace.ScaledTraceProfileUniformSupport
import Schauder.Estimates.Translation.Trace.TraceDerivativeKernel

open Set Filter MeasureTheory
open scoped NNReal Interval BigOperators

namespace Schauder

theorem fderiv_scaledTraceProfile_apply_tangent
    {n : ℕ} (j : ℕ) {ψ : Vec n → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ENat)) ψ)
    {R : ℝ} (hR : 0 ≤ R) (hsupp : tsupport ψ ⊆ Metric.closedBall (0 : Vec n) R)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (x w : Vec n) :
    fderiv ℝ (fun q : ℝ × Vec n => scaledTraceProfile j ψ q.1 q.2) (r, x) (0, w) =
      scaledTraceProfile (j + 1) (traceTangentKernel w ψ) r x := by
  have hregular := scaledTraceProfile_smooth_uniform_support j hψ hR hsupp
  have hopen : IsOpen
      (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (Vec n))) :=
    isOpen_Ioo.prod isOpen_univ
  have hmem : (r, x) ∈
      Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (Vec n)) :=
    ⟨⟨hr, hr₁⟩, Set.mem_univ x⟩
  have hjoint : DifferentiableAt ℝ
      (fun q : ℝ × Vec n => scaledTraceProfile j ψ q.1 q.2) (r, x) :=
    (hregular.1.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  let L : Vec n →L[ℝ] ℝ × Vec n :=
    ContinuousLinearMap.inr ℝ ℝ (Vec n)
  have hmap : HasFDerivAt (fun u : Vec n => (r, u)) L x := by
    exact hasFDerivAt_prodMk_right (𝕜 := ℝ) r x
  have hfixed : HasFDerivAt (fun u : Vec n => scaledTraceProfile j ψ r u)
      ((fderiv ℝ (fun q : ℝ × Vec n => scaledTraceProfile j ψ q.1 q.2) (r, x)).comp L) x := by
    simpa only [Function.comp_def] using hjoint.hasFDerivAt.comp x hmap
  have heval := congrArg (fun A : Vec n →L[ℝ] ℝ => A w) hfixed.fderiv
  have heval' :
      fderiv ℝ (fun q : ℝ × Vec n => scaledTraceProfile j ψ q.1 q.2)
          (r, x) (0, w) =
        fderiv ℝ (fun u : Vec n => scaledTraceProfile j ψ r u) x w := by
    simpa [ContinuousLinearMap.comp_apply, L] using heval.symm
  rw [heval']
  exact fderiv_scaledTraceProfile_apply j hr x w
    (hψ.differentiable (by simp) (r⁻¹ • x))

end Schauder
