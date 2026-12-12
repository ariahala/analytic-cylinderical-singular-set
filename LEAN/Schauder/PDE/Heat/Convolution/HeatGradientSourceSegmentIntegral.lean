import Schauder.PDE.Heat.Hessian.HeatHessianSegmentIntegral

namespace Schauder

open MeasureTheory

/-- Express a scalar-kernel convolution increment by the FTC along a segment. -/
theorem integral_scalarSource_convolution_sub_eq_lineFTC
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure E) (K : E → ℝ) (a : E → F) (x x' : E) (hK : ContDiff ℝ 1 K)
    (hx : Integrable (fun y => K (x - y) • a y) μ)
    (hx' : Integrable (fun y => K (x' - y) • a y) μ) :
    (∫ y, K (x' - y) • a y ∂μ) - (∫ y, K (x - y) • a y ∂μ) =
      ∫ y, (∫ s in (0 : ℝ)..1,
        fderiv ℝ K (x + s • (x' - x) - y) (x' - x)) • a y ∂μ := by
  rw [← integral_sub hx' hx]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro y
  let d : E := x' - x
  let segment (s : ℝ) : E := x + s • d - y
  let deriv (s : ℝ) : ℝ := fderiv ℝ K (segment s) d
  have hsegment : Continuous segment :=
    (continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const
  have hderiv (s : ℝ) : HasDerivAt (fun r => K (segment r)) (deriv s) s := by
    let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight d
    have hL : HasFDerivAt L L s := L.hasFDerivAt
    have hL_fun : (L : ℝ → E) = fun r => r • d := by
      funext r
      simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    have hsmul : HasDerivAt (fun r : ℝ => r • d) d s := by
      simpa only [hL_fun, one_smul] using hL.hasDerivAt
    have hs : HasDerivAt segment d s := by
      have hs' := ((hasDerivAt_const s x).add hsmul).sub (hasDerivAt_const s y)
      change HasDerivAt segment (0 + d - 0) s at hs'
      simpa only [zero_add, sub_zero] using hs'
    have hKs := ((hK.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp
      s hs.hasFDerivAt
    have h := hKs.hasDerivAt
    change HasDerivAt (fun r => K (segment r))
      (fderiv ℝ K (segment s) ((1 : ℝ) • d)) s at h
    simpa only [deriv, one_smul] using h
  have hcont : Continuous deriv :=
    ((hK.continuous_fderiv one_ne_zero).comp hsegment).clm_apply continuous_const
  have hint : IntervalIntegrable deriv volume 0 1 := hcont.intervalIntegrable 0 1
  have hFTC : (∫ s in (0 : ℝ)..1, deriv s) =
      K (segment 1) - K (segment 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hint
  have hzero : segment 0 = x - y := by
    simp only [segment, zero_smul, add_zero]
  have hone : segment 1 = x' - y := by
    change x + (1 : ℝ) • (x' - x) - y = x' - y
    rw [one_smul, add_comm x, sub_add_cancel]
  change K (x' - y) • a y - K (x - y) • a y =
    (∫ s in (0 : ℝ)..1, deriv s) • a y
  rw [hFTC, hone, hzero, sub_smul]

end Schauder
