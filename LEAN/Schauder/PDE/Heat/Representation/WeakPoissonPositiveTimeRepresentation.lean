import Schauder.PDE.Heat.Representation.WeakPoissonHeatDifferentiation
import Schauder.PDE.Heat.Convolution.CompactSupportHeatTimeDifferentiation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ContDiff

/-- For compactly supported weak Poisson data, the change in the heat convolution
of `u` over a positive-time interval is the time integral of the heat convolution
of its weak Laplacian `F`. -/
theorem heatConvolution_sub_eq_intervalIntegral_of_weakPoisson
    {N M : ℕ} {u F : Vec N → Vec M}
    (hu : Integrable u) (hcu : HasCompactSupport u)
    (hF : Integrable F) (hcF : HasCompactSupport F)
    (hweak : ∀ φ : Vec N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
      (∫ y, (∑ i : Fin N, fderiv ℝ
        (fun z : Vec N => fderiv ℝ φ z (e i)) y (e i)) • u y) =
        ∫ y, φ y • F y)
    (x : Vec N) {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) :
    (∫ y, heatKernel T (x - y) • u y) -
        (∫ y, heatKernel ε (x - y) • u y) =
      ∫ t in ε..T, (∫ y, heatKernel t (x - y) • F y) := by
  let U (t : ℝ) := ∫ y, heatKernel t (x - y) • u y
  let G (t : ℝ) := ∫ y, heatKernel t (x - y) • F y
  have hpos (t : ℝ) (ht : t ∈ uIcc ε T) : 0 < t := by
    rw [uIcc_of_le hεT] at ht
    exact hε.trans_le ht.1
  have hU (t : ℝ) (ht : t ∈ uIcc ε T) : HasDerivAt U (G t) t :=
    hasDerivAt_heatConvolution_of_compactSupport_weakPoisson
      hu hcu hF hcF hweak x (hpos t ht)
  have hG : ContinuousOn G (uIcc ε T) := by
    intro t ht
    exact (hasDerivAt_heatKernel_convolution_of_integrable_compactSupport
      hF hcF x (hpos t ht)).continuousAt.continuousWithinAt
  have hGint : IntervalIntegrable G volume ε T := hG.intervalIntegrable
  change U T - U ε = ∫ t in ε..T, G t
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hU hGint).symm

end Schauder
