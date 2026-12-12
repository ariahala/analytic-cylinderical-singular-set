import Schauder.Estimates.Translation.Trace.TraceDerivativeKernel

namespace Schauder

/-- The radial and tangential derivative profiles are supported in the
same closed set as the undifferentiated profile. -/
theorem tsupport_traceDerivativeKernels_subset {n : ℕ} (ψ : Vec n → ℝ)
    (j : ℕ) (v : Vec n) :
    tsupport (traceScaleKernel j ψ) ⊆ tsupport ψ ∧
      tsupport (traceTangentKernel v ψ) ⊆ tsupport ψ := by
  refine ⟨closure_minimal ?_ isClosed_closure, tsupport_fderiv_apply_subset ℝ v⟩
  intro x hx
  by_contra hout
  have hψ : ψ x = 0 := image_eq_zero_of_notMem_tsupport hout
  have hD : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hout
  exact hx (by simp only [traceScaleKernel, hψ, hD, mul_zero,
    ContinuousLinearMap.zero_apply, sub_zero])

end Schauder
