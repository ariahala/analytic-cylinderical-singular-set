import Schauder.PDE.Radial.Cutoff.RadialLogCutoff
import Schauder.PDE.Radial.Lifting.RadialSliceLaplacian
import Schauder.PDE.Radial.Coordinates.FlatCartesianChart

namespace Schauder

open Filter Set
open scoped BigOperators Topology

private theorem secondFDeriv_eq_affineLine
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fderiv ℝ f) x v v =
      deriv (deriv (fun t : ℝ => f (x + t • v))) 0 := by
  let φ : ℝ → E := fun t => x + t • v
  change fderiv ℝ (fderiv ℝ f) x v v = deriv (deriv (f ∘ φ)) 0
  have hφ0 : φ 0 = x := by
    simp only [φ, zero_smul, add_zero]
  have hφ (t : ℝ) : HasDerivAt φ v t := by
    simpa only [φ, id_eq, one_smul] using
      (((hasDerivAt_id t).smul_const v).const_add x)
  have hcont : Continuous φ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hfNear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by decide)
  have hfNear' : ∀ᶠ y in 𝓝 (φ 0), ContDiffAt ℝ 2 f y := by
    rw [hφ0]
    exact hfNear
  have hfAlong : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (φ t) :=
    hcont.continuousAt.eventually hfNear'
  have hlocal :
      deriv (f ∘ φ) =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ f (φ t) v := by
    filter_upwards [hfAlong] with t ht
    exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hφ t)).deriv
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hdf' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (φ 0) := by
    rw [hφ0]
    exact (hdf.differentiableAt (by decide)).hasFDerivAt
  have hchain :
      HasDerivAt (fderiv ℝ f ∘ φ) (fderiv ℝ (fderiv ℝ f) x v) 0 :=
    hdf'.comp_hasDerivAt 0 (hφ 0)
  have heval : HasDerivAt (fun t => fderiv ℝ f (φ t) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hchain
  exact (heval.congr_of_eventuallyEq hlocal).deriv.symm

/-- The flat coordinate Laplacian of the logarithmic cutoff is its radial
Laplacian off the axis and vanishes on the axis. -/
theorem sum_secondFDeriv_flatRadialLogCutoff
    (k n : ℕ) (L : ℝ) (hL : 0 < L) (x : Vec (k + n)) :
    let P : Vec (k + n) → Vec k :=
      Prod.fst ∘ (EuclideanSpace.finAddEquivProd : Vec (k + n) ≃L[ℝ] Vec k × Vec n)
    let χ : Vec (k + n) → ℝ := fun y => radialLogCutoff L ‖P y‖
    let e := EuclideanSpace.basisFun (Fin (k + n)) ℝ
    (∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ χ) x (e i) (e i)) =
      if P x = 0 then 0 else
        deriv (deriv (radialLogCutoff L)) ‖P x‖ +
          (((k : ℝ) - 1) / ‖P x‖) * deriv (radialLogCutoff L) ‖P x‖ := by
  intro P χ e
  let A : Vec (k + n) →L[ℝ] Vec k :=
    (ContinuousLinearMap.fst ℝ (Vec k) (Vec n)).comp
      (EuclideanSpace.finAddEquivProd : Vec (k + n) ≃L[ℝ] Vec k × Vec n).toContinuousLinearMap
  have hcut := radialLogCutoff_properties L hL
  by_cases hx : P x = 0
  · rw [if_pos hx]
    let U : Set (Vec (k + n)) := {y | ‖P y‖ < Real.exp (-2 * L)}
    have hcont : Continuous (fun y : Vec (k + n) => ‖P y‖) := A.continuous.norm
    have hU : IsOpen U := isOpen_Iio.preimage hcont
    have hxU : x ∈ U := by
      change ‖P x‖ < Real.exp (-2 * L)
      rw [hx, norm_zero]
      exact Real.exp_pos _
    have hd : fderiv ℝ χ =ᶠ[𝓝 x] fun _ => (0 : Vec (k + n) →L[ℝ] ℝ) := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      have hχ : χ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact hcut.2.1 ‖P z‖ (show ‖P z‖ < Real.exp (-2 * L) from hz).le
      calc
        fderiv ℝ χ y = fderiv ℝ (Function.const (Vec (k + n)) (0 : ℝ)) y :=
          hχ.fderiv_eq (𝕜 := ℝ)
        _ = 0 := by simp only [fderiv_const, Pi.zero_apply]
    have hdd : fderiv ℝ (fderiv ℝ χ) x = 0 := by
      calc
        fderiv ℝ (fderiv ℝ χ) x =
            fderiv ℝ (Function.const (Vec (k + n)) (0 : Vec (k + n) →L[ℝ] ℝ)) x :=
          hd.fderiv_eq (𝕜 := ℝ)
        _ = 0 := by simp only [fderiv_const, Pi.zero_apply]
    simp only [hdd, ContinuousLinearMap.zero_apply, Finset.sum_const_zero]
  · rw [if_neg hx]
    have hu : ContDiff ℝ 2 (radialLogCutoff L) := hcut.1.of_le (by simp)
    have hn : ContDiffAt ℝ 2 (fun z : Vec k => ‖z‖) (P x) := by
      first
      | exact contDiffAt_norm ℝ hx
      | exact contDiffAt_norm hx
    have hnorm : ContDiffAt ℝ 2 (fun y : Vec (k + n) => ‖P y‖) x :=
      hn.comp x A.contDiff.contDiffAt
    have hχ : ContDiffAt ℝ 2 χ x := hu.contDiffAt.comp x hnorm
    have hP (t : ℝ) (v : Vec (k + n)) : P (x + t • v) = P x + t • P v := by
      change A (x + t • v) = A x + t • A v
      rw [map_add, map_smul]
    let er := EuclideanSpace.basisFun (Fin k) ℝ
    have he (i : Fin (k + n)) : e i = EuclideanSpace.single i 1 := by
      first | rfl | simp only [e, EuclideanSpace.basisFun_apply]
    have her (i : Fin k) : er i = EuclideanSpace.single i 1 := by
      first | rfl | simp only [er, EuclideanSpace.basisFun_apply]
    have hr (i : Fin k) : P (e (Fin.castAdd n i)) = er i := by
      rw [he, her]
      exact congrArg Prod.fst (finAddEquivProd_single_castAdd (n := n) i 1)
    have ht (j : Fin n) : P (e (Fin.natAdd k j)) = 0 := by
      rw [he]
      exact congrArg Prod.fst (finAddEquivProd_single_natAdd (k := k) j 1)
    let H : Fin (k + n) → ℝ := fun i => fderiv ℝ (fderiv ℝ χ) x (e i) (e i)
    have hline (i : Fin (k + n)) :
        H i = deriv (deriv (fun t : ℝ =>
          radialLogCutoff L ‖P x + t • P (e i)‖)) 0 := by
      have hslice : (fun t : ℝ => χ (x + t • e i)) =
          fun t : ℝ => radialLogCutoff L ‖P x + t • P (e i)‖ := by
        funext t
        change radialLogCutoff L ‖P (x + t • e i)‖ =
          radialLogCutoff L ‖P x + t • P (e i)‖
        rw [hP]
      exact (secondFDeriv_eq_affineLine χ x (e i) hχ).trans (by rw [hslice])
    have hrad : (∑ i : Fin k, H (Fin.castAdd n i)) =
        deriv (deriv (radialLogCutoff L)) ‖P x‖ +
          (((k : ℝ) - 1) / ‖P x‖) * deriv (radialLogCutoff L) ‖P x‖ := by
      calc
        (∑ i : Fin k, H (Fin.castAdd n i)) =
            ∑ i : Fin k, deriv (deriv (fun t : ℝ =>
              radialLogCutoff L ‖P x + t • er i‖)) 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hline, hr]
        _ = _ := by
          simpa only [smul_eq_mul] using
            radialSlice_sum_secondDeriv er (P x) hx (radialLogCutoff L) hu.contDiffAt
    have htan (j : Fin n) : H (Fin.natAdd k j) = 0 := by
      rw [hline, ht j]
      simp only [smul_zero, add_zero]
      have hfirst : deriv (fun _ : ℝ => radialLogCutoff L ‖P x‖) =
          fun _ : ℝ => (0 : ℝ) :=
        funext fun t => (hasDerivAt_const t (radialLogCutoff L ‖P x‖)).deriv
      rw [hfirst]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv
    change (∑ i : Fin (k + n), H i) = _
    rw [Fin.sum_univ_add, hrad]
    simp only [htan, Finset.sum_const_zero, add_zero]

end Schauder
