import Schauder.Basic
import Schauder.PDE.Radial.Lifting.RadialSliceLaplacian

namespace Schauder

open Filter
open scoped BigOperators Topology

/-- The radial coordinate trace of the Hessian of a norm-dependent lift. -/
theorem radialLift_sum_radial_hessian
    {k d : ℕ} (u : ℝ → Vec d) (x : Vec k) (hx : x ≠ 0)
    (hu : ContDiffAt ℝ 2 u ‖x‖) :
    let U : Vec k → Vec d := fun a => u ‖a‖
    let e := EuclideanSpace.basisFun (Fin k) ℝ
    (∑ i : Fin k, ((fderiv ℝ (fderiv ℝ U) x) (e i)) (e i)) =
      deriv (deriv u) ‖x‖ + (((k : ℝ) - 1) / ‖x‖) • deriv u ‖x‖ := by
  intro U e
  have hn : ContDiffAt ℝ 2 (fun a : Vec k => ‖a‖) x := by
    first
    | exact contDiffAt_norm hx
    | exact contDiffAt_norm ℝ hx
    | exact contDiffAt_id.norm ℝ hx
    | exact contDiffAt_id.norm hx
  have hU : ContDiffAt ℝ 2 U x := hu.comp x hn
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ U) x := hU.fderiv_right (by norm_num)
  have hbridge (v : Vec k) :
      deriv (deriv (fun t : ℝ => u ‖x + t • v‖)) 0 =
        ((fderiv ℝ (fderiv ℝ U) x) v) v := by
    let line : ℝ → Vec k := fun t => x + t • v
    change deriv (deriv (U ∘ line)) 0 = _
    have hzero : line 0 = x := by
      simp only [line, zero_smul, add_zero]
    have hline (t : ℝ) : HasDerivAt line v t := by
      have h := ((hasDerivAt_id t).smul_const v).const_add x
      simp only [id_eq, one_smul] at h
      exact h
    have hcont : Continuous line :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnear : ∀ᶠ a in 𝓝 (line 0), ContDiffAt ℝ 2 U a := by
      rw [hzero]
      exact hU.eventually (by decide)
    have halong : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 U (line t) :=
      hcont.continuousAt.eventually hnear
    have hlocal :
        deriv (U ∘ line) =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ U (line t) v := by
      filter_upwards [halong] with t ht
      exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
        (hline t)).deriv
    have hdf' : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) (line 0) := by
      rw [hzero]
      exact (hdf.differentiableAt (by decide)).hasFDerivAt
    have hchain : HasDerivAt (fderiv ℝ U ∘ line)
        ((fderiv ℝ (fderiv ℝ U) x) v) 0 :=
      hdf'.comp_hasDerivAt 0 (hline 0)
    let eval := ContinuousLinearMap.apply ℝ (Vec d) v
    have heval : HasFDerivAt eval eval ((fderiv ℝ U ∘ line) 0) :=
      eval.hasFDerivAt
    have hsecond : HasDerivAt (fun t => fderiv ℝ U (line t) v)
        (((fderiv ℝ (fderiv ℝ U) x) v) v) 0 :=
      heval.comp_hasDerivAt 0 hchain
    exact (hsecond.congr_of_eventuallyEq hlocal).deriv
  calc
    (∑ i : Fin k, ((fderiv ℝ (fderiv ℝ U) x) (e i)) (e i)) =
        ∑ i : Fin k, deriv (deriv (fun t : ℝ => u ‖x + t • e i‖)) 0 := by
      exact Finset.sum_congr rfl fun i _ => (hbridge (e i)).symm
    _ = _ := radialSlice_sum_secondDeriv e x hx u hu

end Schauder
