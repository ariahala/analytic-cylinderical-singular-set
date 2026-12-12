import Schauder.Analysis.Calculus.SecondFDerivLinearPullback
import Schauder.Estimates.Translation.TranslationAffineSliceOperator

namespace Schauder

open Filter
open scoped Topology

/-- The second derivative of an affine slice evaluates the second Fréchet
derivative twice in the direction of the slice. -/
theorem deriv_deriv_affineSlice_eq_secondFDeriv_of_isOpen
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {z : E → F} (hz : ContDiffOn ℝ 2 z U)
    {p : E} (hp : p ∈ U) (v : E) :
    deriv (deriv (fun t : ℝ => z (p + t • v))) 0 =
      fderiv ℝ (fderiv ℝ z) p v v := by
  let ℓ : ℝ → E := fun t => p + t • v
  have hℓ_zero : ℓ 0 = p := by
    simp only [ℓ, zero_smul, add_zero]
  have hℓ (t : ℝ) : HasDerivAt ℓ v t := by
    have hℓ_eq : ((fun _ : ℝ => p) + (fun s : ℝ => id s • v)) = ℓ := by
      funext s
      rfl
    simpa only [hℓ_eq, one_smul, zero_add] using
      (hasDerivAt_const t p).add ((hasDerivAt_id t).smul_const v)
  have hℓ_mem : ℓ 0 ∈ U := by
    rw [hℓ_zero]
    exact hp
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ℓ t ∈ U :=
    (hℓ 0).continuousAt (hU.mem_nhds hℓ_mem)
  have hnearDeriv :
      deriv (fun t : ℝ => z (ℓ t)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => fderiv ℝ z (ℓ t) v := by
    filter_upwards [hnear] with t ht
    have hdz : DifferentiableAt ℝ z (ℓ t) :=
      (hz.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
    exact (hdz.hasFDerivAt.comp_hasDerivAt t (hℓ t)).deriv
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ z) U :=
    hz.fderiv_of_isOpen hU (by exact le_rfl)
  have hd : DifferentiableAt ℝ (fderiv ℝ z) (ℓ 0) :=
    (hfd.contDiffAt (hU.mem_nhds hℓ_mem)).differentiableAt (by simp)
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ z (ℓ t))
      (fderiv ℝ (fderiv ℝ z) p v) 0 := by
    rw [← hℓ_zero]
    exact hd.hasFDerivAt.comp_hasDerivAt 0 (hℓ 0)
  have heval : HasDerivAt (fun t : ℝ => fderiv ℝ z (ℓ t) v)
      (fderiv ℝ (fderiv ℝ z) p v v) 0 :=
    (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt 0 hcomp
  change deriv (deriv (fun t : ℝ => z (ℓ t))) 0 = _
  exact hnearDeriv.deriv_eq.trans heval.deriv

end Schauder
