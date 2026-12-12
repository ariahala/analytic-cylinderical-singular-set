import Schauder.Estimates.Translation.Trace.ScaledTraceProfileConvolutionDerivative

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open Set MeasureTheory
open scoped NNReal

/-- A tangential derivative of a scaled profile convolution replaces the profile
by its tangential derivative and raises the scaling order. -/
theorem fderiv_scaledTraceProfile_convolution_apply_tangential
    {n : ℕ} (j : ℕ) {ψ : Vec n → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ENat)) ψ)
    {R : ℝ} (hR : 0 ≤ R) (hsupp : tsupport ψ ⊆ Metric.closedBall (0 : Vec n) R)
    {H α : ℝ≥0} (hα : 0 < α) {F : Vec n → E} (hF : HolderWith H α F)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (y w : Vec n) :
    fderiv ℝ (fun q : ℝ × Vec n =>
        ∫ t : Vec n, scaledTraceProfile j ψ q.1 (q.2 - t) • F t) (r, y) (0, w) =
      ∫ t : Vec n, scaledTraceProfile (j + 1)
        (fun z => fderiv ℝ ψ z w) r (y - t) • F t := by
  let K := fun q : ℝ × Vec n => scaledTraceProfile j ψ q.1 q.2
  let S := Ioo (0 : ℝ) 1 ×ˢ (univ : Set (Vec n))
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hmem (x : Vec n) : (r, x) ∈ S := ⟨⟨hr, hr₁⟩, mem_univ x⟩
  have hK₁ : ContDiffOn ℝ 1 K S :=
    (scaledTraceProfile_smooth_uniform_support j hψ hR hsupp).1.of_le (by simp)
  have hpoint (x : Vec n) : fderiv ℝ K (r, x) (0, w) =
      scaledTraceProfile (j + 1) (fun z => fderiv ℝ ψ z w) r x := by
    have hKdiff := (hK₁.contDiffAt (hS.mem_nhds (hmem x))).differentiableAt_one
    have hSlice := hKdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) r x)
    have heval := congrArg (fun A : Vec n →L[ℝ] ℝ => A w) hSlice.fderiv
    change fderiv ℝ (scaledTraceProfile j ψ r) x w = fderiv ℝ K (r, x) (0, w) at heval
    exact heval.symm.trans
      (fderiv_scaledTraceProfile_apply j hr x w (hψ.differentiable (by simp)).differentiableAt)
  calc
    _ = ∫ t : Vec n, (fderiv ℝ K (r, y - t) (0, w)) • F t :=
      fderiv_scaledTraceProfile_convolution_apply j hψ hR hsupp hα hF hr hr₁ y 0 w
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t =>
      congrArg (fun c : ℝ => c • F t) (hpoint (y - t)))

end Schauder
