import Schauder.PDE.Heat.Kernel.HeatThirdDirectionalMomentScaling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Schauder

open MeasureTheory

/-- A translated difference is the integral of its derivative along the
segment, even after applying a spatially varying continuous linear map and
integrating in space. -/
theorem integral_convolution_sub_eq_segment_integral
    {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure E} (K : E → G) (hK : ContDiff ℝ 1 K)
    (P : E → (G →L[ℝ] F)) (x y : E) :
    (∫ z, P z (K (x - z) - K (y - z)) ∂μ) =
      ∫ z, (∫ s in (0 : ℝ)..1,
        P z (fderiv ℝ K (y + s • (x - y) - z) (x - y))) ∂μ := by
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  let d : E := x - y
  let segment (s : ℝ) : E := y + s • d - z
  let deriv (s : ℝ) : F := P z (fderiv ℝ K (segment s) d)
  have hsegment : Continuous segment :=
    (continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const
  have hderiv (s : ℝ) :
      HasDerivAt (fun r => P z (K (segment r))) (deriv s) s := by
    let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight d
    have hL : HasFDerivAt L L s := L.hasFDerivAt
    have hL_fun : (L : ℝ → E) = fun r => r • d := by
      funext r
      simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    have hsmul : HasDerivAt (fun r : ℝ => r • d) d s := by
      simpa only [hL_fun, one_smul] using hL.hasDerivAt
    have hs : HasDerivAt segment d s := by
      have hs' := ((hasDerivAt_const s y).add hsmul).sub (hasDerivAt_const s z)
      change HasDerivAt segment (0 + d - 0) s at hs'
      simpa only [zero_add, sub_zero] using hs'
    have hKs := ((hK.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp
      s hs.hasFDerivAt
    have hPs := (P z).hasFDerivAt.comp s hKs
    simpa [deriv, Function.comp_def, ContinuousLinearMap.smulRight_apply] using
      hPs.hasDerivAt
  have hcont : Continuous deriv :=
    (P z).continuous.comp
      (((hK.continuous_fderiv one_ne_zero).comp hsegment).clm_apply continuous_const)
  have hint : IntervalIntegrable deriv volume 0 1 := hcont.intervalIntegrable 0 1
  have hFTC : (∫ s in (0 : ℝ)..1, deriv s) =
      P z (K (segment 1)) - P z (K (segment 0)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hint
  have hzero : segment 0 = y - z := by
    simp only [segment, zero_smul, add_zero]
  have hone : segment 1 = x - z := by
    change y + (1 : ℝ) • (x - y) - z = x - z
    rw [one_smul, add_comm y, sub_add_cancel]
  change P z (K (x - z) - K (y - z)) =
    (∫ s in (0 : ℝ)..1, deriv s)
  simpa only [hzero, hone, map_sub] using hFTC.symm

end Schauder
