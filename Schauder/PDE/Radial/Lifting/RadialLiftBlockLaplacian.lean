import Schauder.PDE.Radial.Lifting.RadialLiftRadialHessian
import Schauder.PDE.Radial.Lifting.RadialLiftTangentialHessian
import Schauder.PDE.Radial.Lifting.RadialSliceLaplacian

namespace Schauder

open Filter
open scoped BigOperators Topology

private theorem affineSlice_derivatives
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (q d : E) (s : ℝ) (hf : ContDiffAt ℝ 2 f q) :
    let g : ℝ → F := fun t => f (q + (t - s) • d)
    deriv g s = fderiv ℝ f q d ∧
      deriv (deriv g) s = (fderiv ℝ (fderiv ℝ f) q) d d := by
  let line : ℝ → E := fun t => q + (t - s) • d
  change deriv (f ∘ line) s = _ ∧ deriv (deriv (f ∘ line)) s = _
  have hzero : line s = q := by
    simp only [line, sub_self, zero_smul, add_zero]
  have hline (t : ℝ) : HasDerivAt line d t := by
    have h := (((hasDerivAt_id t).sub_const s).smul_const d).const_add q
    simpa only [id_eq, one_smul] using h
  have hcont : Continuous line :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hnear : ∀ᶠ a in 𝓝 (line s), ContDiffAt ℝ 2 f a := by
    rw [hzero]
    exact hf.eventually (by decide)
  have halong : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 2 f (line t) :=
    hcont.continuousAt.eventually hnear
  have hlocal :
      deriv (f ∘ line) =ᶠ[𝓝 s] fun t => fderiv ℝ f (line t) d := by
    filter_upwards [halong] with t ht
    exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (hline t)).deriv
  have hf' : HasFDerivAt f (fderiv ℝ f q) (line s) := by
    rw [hzero]
    exact (hf.differentiableAt (by decide)).hasFDerivAt
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) q := hf.fderiv_right (by norm_num)
  have hdf' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) (line s) := by
    rw [hzero]
    exact (hdf.differentiableAt (by decide)).hasFDerivAt
  have hchain : HasDerivAt (fderiv ℝ f ∘ line)
      ((fderiv ℝ (fderiv ℝ f) q) d) s :=
    hdf'.comp_hasDerivAt s (hline s)
  let eval := ContinuousLinearMap.apply ℝ F d
  have heval : HasFDerivAt eval eval ((fderiv ℝ f ∘ line) s) :=
    eval.hasFDerivAt
  have hsecond : HasDerivAt (fun t => fderiv ℝ f (line t) d)
      ((fderiv ℝ (fderiv ℝ f) q) d d) s :=
    heval.comp_hasDerivAt s hchain
  exact ⟨(hf'.comp_hasDerivAt s (hline s)).deriv,
    (hsecond.congr_of_eventuallyEq hlocal).deriv⟩

/-- The radial and tangential coordinate traces of the lifted Hessian at a
positive-radius point. -/
theorem radialLift_blockLaplacian_vec
    {k n d : ℕ}
    (z : Point n → Vec d) (x : Vec k) (y : Vec n)
    (hz : ContDiffOn ℝ 2 z (cylinder n 1)) (hp : (‖x‖, y) ∈ cylinder n 1) :
    let v : Vec k × Vec n → Vec d := fun a => z (‖a.1‖, a.2)
    let er := EuclideanSpace.basisFun (Fin k) ℝ
    let et := EuclideanSpace.basisFun (Fin n) ℝ
    (∑ i : Fin k, (fderiv ℝ (fderiv ℝ v) (x, y)) (er i, 0) (er i, 0)) +
      (∑ j : Fin n, (fderiv ℝ (fderiv ℝ v) (x, y)) (0, et j) (0, et j)) =
      (fderiv ℝ (fderiv ℝ z) (‖x‖, y)) (1, 0) (1, 0) +
        (((k : ℝ) - 1) / ‖x‖) • (fderiv ℝ z (‖x‖, y)) (1, 0) +
        (∑ j : Fin n, (fderiv ℝ (fderiv ℝ z) (‖x‖, y)) (0, et j) (0, et j)) := by
  intro v er et
  have hr : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1 := hp.1
  have hx : x ≠ 0 := norm_pos_iff.mp hr.1
  have hopen : IsOpen (cylinder n 1) := isOpen_Ioo.prod Metric.isOpen_ball
  have hzAt : ContDiffAt ℝ 2 z (‖x‖, y) := hz.contDiffAt (hopen.mem_nhds hp)
  let u : ℝ → Vec d := fun r => z (r, y)
  let U : Vec k → Vec d := fun a => u ‖a‖
  have hslice : ContDiffAt ℝ 2 (fun r : ℝ => (r, y)) ‖x‖ := by
    fun_prop
  have hu : ContDiffAt ℝ 2 u ‖x‖ := hzAt.comp ‖x‖ hslice
  have hnorm : ContDiffAt ℝ 2 (fun a : Vec k => ‖a‖) x := by
    first
    | exact contDiffAt_norm hx
    | exact contDiffAt_norm ℝ hx
    | fun_prop
  have hU : ContDiffAt ℝ 2 U x := hu.comp x hnorm
  have hfst : ContDiffAt ℝ 2 (fun a : Vec k × Vec n => a.1) (x, y) := by
    fun_prop
  have hsnd : ContDiffAt ℝ 2 (fun a : Vec k × Vec n => a.2) (x, y) := by
    fun_prop
  have hnFst : ContDiffAt ℝ 2 (fun a : Vec k × Vec n => ‖a.1‖) (x, y) :=
    hnorm.comp (x, y) hfst
  have hlift : ContDiffAt ℝ 2 (fun a : Vec k × Vec n => (‖a.1‖, a.2)) (x, y) := by
    first
    | exact hnFst.prodMk hsnd
    | exact hnFst.prod hsnd
    | fun_prop
  have hv : ContDiffAt ℝ 2 v (x, y) := hzAt.comp (x, y) hlift
  have hradialBlock :
      (∑ i : Fin k, (fderiv ℝ (fderiv ℝ v) (x, y)) (er i, 0) (er i, 0)) =
        ∑ i : Fin k, (fderiv ℝ (fderiv ℝ U) x) (er i) (er i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlines :
        (fun t : ℝ => v ((x, y) + (t - 0) • (er i, (0 : Vec n)))) =
          (fun t : ℝ => U (x + (t - 0) • er i)) := by
      funext t
      change z (‖x + (t - 0) • er i‖, y + (t - 0) • (0 : Vec n)) =
        z (‖x + (t - 0) • er i‖, y)
      rw [smul_zero, add_zero]
    have hvLine := (affineSlice_derivatives v (x, y) (er i, 0) 0 hv).2
    have hULine := (affineSlice_derivatives U x (er i) 0 hU).2
    rw [hlines] at hvLine
    exact hvLine.symm.trans hULine
  have hradialTrace :
      (∑ i : Fin k, (fderiv ℝ (fderiv ℝ U) x) (er i) (er i)) =
        deriv (deriv u) ‖x‖ + (((k : ℝ) - 1) / ‖x‖) • deriv u ‖x‖ :=
    radialLift_sum_radial_hessian u x hx hu
  have hzLine :
      (fun t : ℝ => z ((‖x‖, y) + (t - ‖x‖) • ((1, 0) : Point n))) = u := by
    funext t
    change z (‖x‖ + (t - ‖x‖) * 1, y + (t - ‖x‖) • (0 : Vec n)) = z (t, y)
    rw [mul_one, smul_zero, add_zero, show ‖x‖ + (t - ‖x‖) = t by ring]
  have hzDerivs := affineSlice_derivatives z (‖x‖, y) (1, 0) ‖x‖ hzAt
  dsimp only at hzDerivs
  rw [hzLine] at hzDerivs
  have htangentialBlock :
      (∑ j : Fin n, (fderiv ℝ (fderiv ℝ v) (x, y)) (0, et j) (0, et j)) =
        ∑ j : Fin n, (fderiv ℝ (fderiv ℝ z) (‖x‖, y)) (0, et j) (0, et j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact radialLift_tangential_fderiv_fderiv z x y (et j) (et j) hz hx hp
  rw [hradialBlock, hradialTrace, hzDerivs.2, hzDerivs.1, htangentialBlock]

/-- The translation-mode specialization of the radial and tangential traces. -/
theorem radialLift_blockLaplacian
    {k n m : ℕ} (_hk : 2 ≤ k) (_hn : 1 ≤ n)
    (z : Point n → Vec (k + m)) (x : Vec k) (y : Vec n)
    (hz : ContDiffOn ℝ 2 z (cylinder n 1)) (hp : (‖x‖, y) ∈ cylinder n 1) :
    let v : Vec k × Vec n → Vec (k + m) := fun a => z (‖a.1‖, a.2)
    let er := EuclideanSpace.basisFun (Fin k) ℝ
    let et := EuclideanSpace.basisFun (Fin n) ℝ
    (∑ i : Fin k, (fderiv ℝ (fderiv ℝ v) (x, y)) (er i, 0) (er i, 0)) +
      (∑ j : Fin n, (fderiv ℝ (fderiv ℝ v) (x, y)) (0, et j) (0, et j)) =
      (fderiv ℝ (fderiv ℝ z) (‖x‖, y)) (1, 0) (1, 0) +
        (((k : ℝ) - 1) / ‖x‖) • (fderiv ℝ z (‖x‖, y)) (1, 0) +
        (∑ j : Fin n, (fderiv ℝ (fderiv ℝ z) (‖x‖, y)) (0, et j) (0, et j)) :=
  radialLift_blockLaplacian_vec z x y hz hp

end Schauder
