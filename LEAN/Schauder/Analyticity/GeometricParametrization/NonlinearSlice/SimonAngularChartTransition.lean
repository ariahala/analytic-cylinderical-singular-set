import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartLinearJacobian

/-! # Changes of angular chart in a Euclidean Simon parametrization -/

namespace Schauder.Analyticity

open Set Filter
open scoped Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)}

/-- Extend an angular derivative by the identity in the base variables and
conjugate it by the Euclidean source coordinate map. -/
noncomputable def simonAngularFrameChange (n : ℕ) (hk : k = l+1) (H : Vec l →L[ℝ] Vec l) :
    Vec (k+n) →L[ℝ] Vec (k+n) :=
  let T := simonEuclideanChartCoords n hk
  T.symm.toContinuousLinearMap.comp (((ContinuousLinearMap.id ℝ (Point n)).prodMap H).comp T.toContinuousLinearMap)

theorem simonEuclideanChartCoords_frameChange (hk : k = l+1) (H : Vec l →L[ℝ] Vec l) (u : Vec (k+n)) :
    simonEuclideanChartCoords n hk (simonAngularFrameChange n hk H u) =
      ((simonEuclideanChartCoords n hk u).1,H (simonEuclideanChartCoords n hk u).2) := by
  let T := simonEuclideanChartCoords n hk
  change T (T.symm _) = _
  rw [T.apply_symm_apply]
  rfl

theorem det_simonAngularFrameChange (n : ℕ) (hk : k = l+1) (H : Vec l →L[ℝ] Vec l) :
    (simonAngularFrameChange n hk H).toLinearMap.det = H.toLinearMap.det := by
  let T := simonEuclideanChartCoords n hk
  let L := (ContinuousLinearMap.id ℝ (Point n)).prodMap H
  change LinearMap.det ((T.symm.toLinearEquiv : (Point n × Vec l) →ₗ[ℝ] Vec (k+n)) ∘ₗ
    L.toLinearMap ∘ₗ (T.toLinearEquiv : Vec (k+n) →ₗ[ℝ] (Point n × Vec l))) = _
  calc
    _ = L.toLinearMap.det := by
      simpa only [ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm] using
        LinearMap.det_conj L.toLinearMap T.toLinearEquiv.symm
    _ = _ := by
      change (LinearMap.prodMap (LinearMap.id : Point n →ₗ[ℝ] Point n) H.toLinearMap).det = _
      simp [LinearMap.det_prodMap]

/-- Ordinary unsigned Jacobians multiply by the absolute determinant of a
square source coordinate change, regardless of the rank of the first map. -/
theorem regularChartJacobian_comp_source {N D : ℕ} (F : Vec N →L[ℝ] Vec D) (H : Vec N →L[ℝ] Vec N) :
    regularChartJacobian (F.comp H) = regularChartJacobian F * ‖H.toLinearMap.det‖ := by
  rw [regularChartJacobian_eq_normDet,regularChartJacobian_eq_normDet]
  change (F.toLinearMap ∘ₗ H.toLinearMap).normDet = _
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ rfl, LinearMap.normDet_eq_norm_det]

/-- Both the source chart volume and the physical Jacobian acquire the
absolute determinant of the same angular coordinate change. -/
theorem chartDensity_eq_mul_transitionDet (A : LinkAtlas l Γ) {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y) :
    Real.sqrt (linkChartMetric (A.param i) x).det =
      Real.sqrt (linkChartMetric (A.param j) y).det *
        ‖(fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x).toLinearMap.det‖ := by
  let e := A.param i
  let f := A.param j
  let h := fun z => f.symm (e z)
  have ht : e x ∈ f.target := he ▸ f.map_source hy
  have hxy : h x = y := by change f.symm (e x) = y; rw [show e x = f y from he,f.left_inv hy]
  have hh : DifferentiableAt ℝ h x := (A.contDiffAt_transition hx ht 1).differentiableAt (by decide)
  have hf : DifferentiableAt ℝ (fun z => (f z).val) (h x) := by
    rw [hxy]; exact ((A.smooth_param j 1).contDiffAt (f.open_source.mem_nhds hy)).differentiableAt (by decide)
  have hnear : ∀ᶠ z in 𝓝 x, e z ∈ f.target := e.continuousAt hx (f.open_target.mem_nhds ht)
  have heq : (fun z => (e z).val) =ᶠ[𝓝 x] (fun z => (f z).val) ∘ h :=
    hnear.mono fun z hz => (congrArg Subtype.val (f.right_inv hz)).symm
  have hD := ((hf.hasFDerivAt.comp x hh.hasFDerivAt).congr_of_eventuallyEq heq).fderiv
  rw [hxy] at hD
  change regularChartJacobian (fderiv ℝ (fun z => (e z).val) x) =
    regularChartJacobian (fderiv ℝ (fun z => (f z).val) y) * ‖(fderiv ℝ h x).toLinearMap.det‖
  rw [hD,regularChartJacobian_comp_source]

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 950000 in
/-- Chain rule for any ambient field in two link charts. -/
theorem fderiv_simonEuclideanVelocity_transition (A : LinkAtlas l Γ) (hk : k = l+1)
    (W : Point n → Γ → Vec (d+n)) {i j : Fin A.count} {x y : Vec l} (p : Point n)
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y)
    (hW : DifferentiableAt ℝ (simonEuclideanVelocity A hk j W) ((simonEuclideanChartCoords n hk).symm (p,y))) :
    fderiv ℝ (simonEuclideanVelocity A hk i W) ((simonEuclideanChartCoords n hk).symm (p,x)) =
      (fderiv ℝ (simonEuclideanVelocity A hk j W) ((simonEuclideanChartCoords n hk).symm (p,y))).comp
        (simonAngularFrameChange n hk (fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x)) := by
  let T := simonEuclideanChartCoords n hk
  let e := A.param i
  let f := A.param j
  let h := fun z => f.symm (e z)
  let L := fderiv ℝ h x
  let Q := Prod.map (id : Point n → Point n) h
  let R := T.symm ∘ Q ∘ T
  let z := T.symm (p,x)
  have ht : e x ∈ f.target := he ▸ f.map_source hy
  have hxy : h x = y := by change f.symm (e x) = y; rw [show e x = f y from he,f.left_inv hy]
  have hQ : HasFDerivAt Q ((ContinuousLinearMap.id ℝ (Point n)).prodMap L) (p,x) :=
    HasFDerivAt.prodMap (p,x) (hasFDerivAt_id p) ((A.contDiffAt_transition hx ht 1).differentiableAt (by decide)).hasFDerivAt
  have hz : T z = (p,x) := T.apply_symm_apply _
  have hQz : HasFDerivAt Q ((ContinuousLinearMap.id ℝ (Point n)).prodMap L) (T z) := by
    rw [hz]; exact hQ
  have hR : HasFDerivAt R (simonAngularFrameChange n hk L) z :=
    T.symm.hasFDerivAt.comp z (hQz.comp z T.hasFDerivAt)
  have hRz : R z = T.symm (p,y) := by simp [R, Function.comp_def, hz, Q, hxy]
  have hW' : DifferentiableAt ℝ (simonEuclideanVelocity A hk j W) (R z) := by rwa [hRz]
  have hd := hW'.hasFDerivAt.comp z hR
  have hnear : ∀ᶠ w in 𝓝 z, e (T w).2 ∈ f.target := by
    have hc : Continuous (fun w : Vec (k+n) => (T w).2) := continuous_snd.comp T.continuous
    have hc' : Tendsto (fun w => (T w).2) (𝓝 z) (𝓝 (T z).2) := hc.continuousAt
    rw [hz] at hc'
    exact hc' (e.continuousAt hx (f.open_target.mem_nhds ht))
  have hWg : simonEuclideanVelocity A hk i W =ᶠ[𝓝 z] simonEuclideanVelocity A hk j W ∘ R := by
    filter_upwards [hnear] with w hw
    change W (T w).1 (e (T w).2) = W (T (T.symm (Q (T w)))).1 (f (T (T.symm (Q (T w)))).2)
    rw [T.apply_symm_apply]
    exact congrArg (W (T w).1) (f.right_inv hw).symm
  have hD := (hd.congr_of_eventuallyEq hWg).fderiv
  rw [hRz] at hD
  exact hD

end Schauder.Analyticity
