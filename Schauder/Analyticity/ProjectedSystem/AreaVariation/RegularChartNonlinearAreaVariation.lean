import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartLinearJacobian
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyC2NormalGraphVariation
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation of area along a nonlinear parametrized family -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped Topology

open private hasDerivAt_spaceSlice_fderivCLM from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation
open private contDiffAt_spaceSlice_fderiv from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyC2NormalGraphVariation

variable {N D : ℕ}

/-- The mixed derivative of a smooth varying chart is the spatial derivative
of its velocity, in the full operator norm of the differential. -/
theorem hasDerivAt_chartFDeriv_of_velocity (f : ℝ → Vec N → Vec D) (V : Vec N → Vec D)
    {p : Vec N} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (0,p))
    (hV : ∀ᶠ z in 𝓝 p, HasDerivAt (fun t => f t z) (V z) 0) :
    HasDerivAt (fun t => fderiv ℝ (f t) p) (fderiv ℝ V p) 0 :=
  hasDerivAt_spaceSlice_fderivCLM (f := Function.uncurry f) hf hV

set_option maxHeartbeats 900000 in
set_option cleanup.letToHave false in
/-- For an arbitrary jointly smooth nonlinear path of immersions, the area
integral on a measurable subset of a compact chart patch has the derivative
obtained by differentiating the Jacobian at its initial spatial differential. -/
theorem hasDerivAt_integral_regularChartJacobian_nonlinear (f : ℝ → Vec N → Vec D) (V : Vec N → Vec D)
    {B K : Set (Vec N)} (hB : MeasurableSet B) (hBK : B ⊆ K) (hK : IsCompact K)
    (hf : ∀ p ∈ K, ContDiffAt ℝ 2 (Function.uncurry f) (0,p))
    (hV : ∀ p ∈ K, ∀ᶠ z in 𝓝 p, HasDerivAt (fun t => f t z) (V z) 0)
    (hi : ∀ p ∈ K, Function.Injective (fderiv ℝ (f 0) p)) :
    HasDerivAt (fun t : ℝ => ∫ p in B, regularChartJacobian (fderiv ℝ (f t) p))
      (∫ p in B, fderiv ℝ regularChartJacobian (fderiv ℝ (f 0) p) (fderiv ℝ V p)) 0 := by
  let J (z : ℝ × Vec N) := regularChartJacobian (fderiv ℝ (f z.1) z.2)
  let O := {z | ContDiffAt ℝ 1 J z}
  have hO : IsOpen O := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ 1 J z from hz).eventually (by decide)
  have hprod : ({0} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    obtain rfl : t = 0 := ht
    exact (analyticAt_regularChartJacobian (hi p hp)).contDiffAt.comp (0,p)
      (contDiffAt_spaceSlice_fderiv (f := Function.uncurry f) 1 (hf p hp))
  obtain ⟨U,W,hU,_,hzero,hKW,hUW⟩ := generalized_tube_lemma isCompact_singleton hK hO hprod
  have hInt := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume)
    (f := fun t p => J (t,p)) (hU.mem_nhds (hzero (mem_singleton 0))) hK
    ((measure_mono hBK).trans_lt hK.measure_lt_top).ne hBK
    (fun z hz => (hUW ⟨hz.1,hKW hz.2⟩).contDiffWithinAt)
  let J' (p : Vec N) := fderiv ℝ (fun t : ℝ => J (t,p)) 0
  have heval : (∫ p in B, J' p) 1 = ∫ p in B, J' p 1 :=
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).symm.toLinearIsometry.integral_comp_comm J').symm
  apply hInt.hasDerivAt.congr_deriv
  refine heval.trans (setIntegral_congr_fun hB ?_)
  intro p hp
  exact ((analyticAt_regularChartJacobian (hi p (hBK hp))).differentiableAt.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_chartFDeriv_of_velocity f V (hf p (hBK hp)) (hV p (hBK hp)))).deriv

end Schauder.Analyticity
