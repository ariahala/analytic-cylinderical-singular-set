import Schauder.Basic

open Filter
open scoped Topology

namespace Schauder

/-- Pulling back by a continuous linear map pulls back both arguments of
the second Fréchet derivative. -/
theorem fderiv_fderiv_comp_clm_apply_of_contDiffAt
    {E V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] V) (f : V → F) (x a b : E)
    (hf : ContDiffAt ℝ 2 f (L x)) :
    fderiv ℝ (fderiv ℝ (f ∘ L)) x a b =
      fderiv ℝ (fderiv ℝ f) (L x) (L a) (L b) := by
  let P : (V →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E V F).flip L
  have hf₁ : ContDiffAt ℝ 1 f (L x) := hf.of_le (by norm_num)
  have hnear : ∀ᶠ z in 𝓝 (L x), ContDiffAt ℝ 1 f z := by
    first
    | exact hf₁.eventually
    | (apply hf₁.eventually <;> first | decide | norm_num); done
    | (apply hf.eventually <;> first | decide | norm_num); done
  have hL : Tendsto L (𝓝 x) (𝓝 (L x)) := L.continuous.continuousAt
  have hEq : fderiv ℝ (f ∘ L) =ᶠ[𝓝 x] fun y => P (fderiv ℝ f (L y)) := by
    filter_upwards [hL.eventually hnear] with y hy
    have hdy : DifferentiableAt ℝ f (L y) := hy.differentiableAt (by norm_num)
    exact (hdy.hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) (L x) := by
    apply hf.fderiv_right <;> first | decide | norm_num
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (L x) :=
    hfd.differentiableAt (by norm_num)
  have hp : HasFDerivAt (fun y => P (fderiv ℝ f (L y)))
      (P.comp ((fderiv ℝ (fderiv ℝ f) (L x)).comp L)) x :=
    P.hasFDerivAt.comp x (hd.hasFDerivAt.comp x L.hasFDerivAt)
  have hp' : HasFDerivAt (fderiv ℝ (f ∘ L))
      (P.comp ((fderiv ℝ (fderiv ℝ f) (L x)).comp L)) x := by
    first
    | exact hp.congr_of_eventuallyEq hEq
    | exact hp.congr_of_eventuallyEq hEq.symm
  exact congrArg (fun D : E →L[ℝ] (E →L[ℝ] F) => D a b) hp'.fderiv

end Schauder
