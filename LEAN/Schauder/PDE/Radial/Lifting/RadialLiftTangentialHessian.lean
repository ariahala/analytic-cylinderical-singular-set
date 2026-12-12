import Schauder.Basic
import Schauder.PDE.Radial.Lifting.RadialSliceLaplacian

namespace Schauder

open Filter
open scoped Topology

private theorem hasFDerivAt_tangentialSlice
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (b : A) (a : B) :
    HasFDerivAt (fun t : B => (b, t)) (ContinuousLinearMap.inr ℝ A B) a := by
  let i := ContinuousLinearMap.inr ℝ A B
  have hc : HasFDerivAt (fun _ : B => (b, (0 : B))) 0 a :=
    hasFDerivAt_const (𝕜 := ℝ) (b, (0 : B)) a
  have hs : (fun t : B => (b, (0 : B)) + i t) = (fun t : B => (b, t)) := by
    funext t
    change (b + 0, 0 + t) = (b, t)
    rw [add_zero, zero_add]
  have h := hc.add (i.hasFDerivAt (x := a))
  change HasFDerivAt (fun t : B => (b, (0 : B)) + i t) (0 + i) a at h
  rw [hs, zero_add] at h
  exact h

/-- The tangential Hessian of the radial lift agrees with that of the cylinder
function at the corresponding positive-radius point. -/
theorem radialLift_tangential_fderiv_fderiv
    {k n q : ℕ} (z : Point n → Vec q) (x : Vec k) (y u w : Vec n)
    (hz : ContDiffOn ℝ 2 z (cylinder n 1)) (hx : x ≠ 0)
    (hp : (‖x‖, y) ∈ cylinder n 1) :
    let v : Vec k × Vec n → Vec q := fun p => z (‖p.1‖, p.2)
    (fderiv ℝ (fderiv ℝ v) (x, y)) (0, u) (0, w) =
      (fderiv ℝ (fderiv ℝ z) (‖x‖, y)) (0, u) (0, w) := by
  let v : Vec k × Vec n → Vec q := fun p => z (‖p.1‖, p.2)
  change (fderiv ℝ (fderiv ℝ v) (x, y)) (0, u) (0, w) = _
  let sx : Vec n → Vec k × Vec n := fun a => (x, a)
  let sr : Vec n → Point n := fun a => (‖x‖, a)
  let ix := ContinuousLinearMap.inr ℝ (Vec k) (Vec n)
  let ir := ContinuousLinearMap.inr ℝ ℝ (Vec n)
  have hsx (a : Vec n) : HasFDerivAt sx ix a := hasFDerivAt_tangentialSlice x a
  have hsr (a : Vec n) : HasFDerivAt sr ir a := hasFDerivAt_tangentialSlice ‖x‖ a
  have hopen : IsOpen (cylinder n 1) := isOpen_Ioo.prod Metric.isOpen_ball
  have hzAt : ContDiffAt ℝ 2 z (‖x‖, y) := hz.contDiffAt (hopen.mem_nhds hp)
  have hnorm : ContDiffAt ℝ 2 (fun a : Vec k => ‖a‖) x := by
    first
    | exact contDiffAt_norm hx
    | exact contDiffAt_norm ℝ hx
    | fun_prop
  have hfst : ContDiffAt ℝ 2 (fun p : Vec k × Vec n => p.1) (x, y) := by
    fun_prop
  have hsnd : ContDiffAt ℝ 2 (fun p : Vec k × Vec n => p.2) (x, y) := by
    fun_prop
  have hnFst : ContDiffAt ℝ 2 (fun p : Vec k × Vec n => ‖p.1‖) (x, y) :=
    hnorm.comp (x, y) hfst
  have hlift : ContDiffAt ℝ 2 (fun p : Vec k × Vec n => (‖p.1‖, p.2)) (x, y) := by
    first
    | exact hnFst.prodMk hsnd
    | exact hnFst.prod hsnd
    | fun_prop
  have hvAt : ContDiffAt ℝ 2 v (x, y) := hzAt.comp (x, y) hlift
  have hvLocal : ∀ᶠ p in 𝓝 (x, y), ContDiffAt ℝ 2 v p :=
    hvAt.eventually (by decide)
  have hzLocal : ∀ᶠ p in 𝓝 (‖x‖, y), ContDiffAt ℝ 2 z p :=
    hzAt.eventually (by decide)
  have hsxLim : Tendsto sx (𝓝 y) (𝓝 (x, y)) :=
    (continuous_const.prodMk continuous_id : Continuous sx).continuousAt
  have hsrLim : Tendsto sr (𝓝 y) (𝓝 (‖x‖, y)) :=
    (continuous_const.prodMk continuous_id : Continuous sr).continuousAt
  have hvNear : ∀ᶠ a in 𝓝 y, ContDiffAt ℝ 2 v (sx a) :=
    hsxLim.eventually hvLocal
  have hzNear : ∀ᶠ a in 𝓝 y, ContDiffAt ℝ 2 z (sr a) :=
    hsrLim.eventually hzLocal
  have hpull : v ∘ sx = z ∘ sr := rfl
  let gv : Vec n → Vec q := fun a => fderiv ℝ v (sx a) (0, w)
  let gz : Vec n → Vec q := fun a => fderiv ℝ z (sr a) (0, w)
  have heq : gv =ᶠ[𝓝 y] gz := by
    filter_upwards [hvNear, hzNear] with a hva hza
    have hcv := (hva.differentiableAt (by decide)).hasFDerivAt.comp a (hsx a)
    have hcz := (hza.differentiableAt (by decide)).hasFDerivAt.comp a (hsr a)
    calc
      gv a = fderiv ℝ (v ∘ sx) a w :=
        (congrArg (fun L : Vec n →L[ℝ] Vec q => L w) hcv.fderiv).symm
      _ = fderiv ℝ (z ∘ sr) a w := by rw [hpull]
      _ = gz a := congrArg (fun L : Vec n →L[ℝ] Vec q => L w) hcz.fderiv
  have hdv : ContDiffAt ℝ 1 (fderiv ℝ v) (x, y) := hvAt.fderiv_right (by norm_num)
  have hdz : ContDiffAt ℝ 1 (fderiv ℝ z) (‖x‖, y) := hzAt.fderiv_right (by norm_num)
  let ev := ContinuousLinearMap.apply ℝ (Vec q) ((0, w) : Vec k × Vec n)
  let ez := ContinuousLinearMap.apply ℝ (Vec q) ((0, w) : Point n)
  have hgv : HasFDerivAt gv
      (ev.comp ((fderiv ℝ (fderiv ℝ v) (x, y)).comp ix)) y :=
    ev.hasFDerivAt.comp y ((hdv.differentiableAt (by decide)).hasFDerivAt.comp y (hsx y))
  have hgz : HasFDerivAt gz
      (ez.comp ((fderiv ℝ (fderiv ℝ z) (‖x‖, y)).comp ir)) y :=
    ez.hasFDerivAt.comp y ((hdz.differentiableAt (by decide)).hasFDerivAt.comp y (hsr y))
  exact congrArg (fun L : Vec n →L[ℝ] Vec q => L u)
    (hgv.fderiv.symm.trans (hgz.congr_of_eventuallyEq heq).fderiv)

end Schauder
