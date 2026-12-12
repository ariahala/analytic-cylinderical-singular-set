import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonAngularChartTransition
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalAreaDensity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularVolume

/-! # Chart independence of the normalized physical area density -/

namespace Schauder.Analyticity

set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000

open Metric Set Filter
open scoped Topology

open private existsUnique_integrationCell from Schauder.Analyticity.Foundations.ModelCone.LinkHausdorffArea
open private momentCoverAtlas from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- A compatible family of angular chart coefficients gives the prescribed
function in every chart, including charts outside the chosen partition cell. -/
theorem simonPrecompactAngularFunction_param_of_compatible (D : AnnularChartCover A)
    (g : Fin A.count → Vec l → ℝ)
    (hg : ∀ i j x y, x ∈ (A.param i).source → y ∈ (A.param j).source →
      A.param i x = A.param j y → g i x = g j y)
    {i : Fin A.count} {x : Vec l} (hx : x ∈ (A.param i).source) :
    simonPrecompactAngularFunction D (fun j => g (D.index j)) (A.param i x) = g i x := by
  let A' := momentCoverAtlas D
  obtain ⟨j,y,hy,he⟩ := (existsUnique_integrationCell A' (A.param i x)).exists
  have he' : A.param (D.index j) y = A.param i x := he
  rw [← he', simonPrecompactAngularFunction_param D _ hy]
  exact hg _ _ _ _ (closedBall_subset_simonAngularSource D j (simonPrecompactAngularCell_subset_closedBall D j hy)) hx he'

/-- Changing the disjoint angular partition preserves a chart-compatible
coefficient at every point of the link. -/
theorem simonPrecompactAngularFunction_eq_of_compatible (D D' : AnnularChartCover A)
    (g : Fin A.count → Vec l → ℝ)
    (hg : ∀ i j x y, x ∈ (A.param i).source → y ∈ (A.param j).source →
      A.param i x = A.param j y → g i x = g j y) :
    simonPrecompactAngularFunction D (fun j => g (D.index j)) =
      simonPrecompactAngularFunction D' (fun j => g (D'.index j)) := by
  funext θ
  obtain ⟨i,hi⟩ := A.covers θ
  have hx := (A.param i).map_target hi
  have h := (simonPrecompactAngularFunction_param_of_compatible D g hg hx).trans
    (simonPrecompactAngularFunction_param_of_compatible D' g hg hx).symm
  rwa [(A.param i).right_inv hi] at h

/-- Extension of an angular change of coordinates commutes with scalar
dilation of the angular block. -/
theorem simonAngularFrameChange_comp_angularDilation (hk : k = l+1) (H : Vec l →L[ℝ] Vec l) (r : ℝ) :
    (simonAngularFrameChange n hk H).comp (simonEuclideanAngularDilation n hk r) =
      (simonEuclideanAngularDilation n hk r).comp (simonAngularFrameChange n hk H) := by
  ext u : 1
  apply (simonEuclideanChartCoords n hk).injective
  simp only [ContinuousLinearMap.comp_apply, simonEuclideanChartCoords_frameChange,
    simonEuclideanChartCoords_angularDilation_apply, map_smul]

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- The true physical differential changes only in its angular source block. -/
theorem fderiv_euclideanLinkChart_transition (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y) :
    fderiv ℝ (P.euclideanLinkChart hk i) ((simonEuclideanChartCoords n hk).symm (p.val,x)) =
      (fderiv ℝ (P.euclideanLinkChart hk j) ((simonEuclideanChartCoords n hk).symm (p.val,y))).comp
        (simonAngularFrameChange n hk (fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x)) := by
  let T := simonEuclideanChartCoords n hk
  have hz : T.symm (p.val,y) ∈ simonEuclideanChartSource A n τ hk j := by
    change T (T.symm (p.val,y)) ∈ (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param j).source
    rw [T.apply_symm_apply]
    exact ⟨p.property,hy⟩
  apply fderiv_simonEuclideanVelocity_transition A hk
    (fun q θ => (splitCoords d n).symm (simonSlicePoint v P.height P.gauge q θ)) p.val hx hy he
  exact (P.euclideanLinkChart_smooth_fullRank hk j (E.smooth_immersion j) hz).1.differentiableAt (by simp)

/-- The radial normalization commutes with the chart transition in the
true Euclidean differential. -/
theorem euclideanNormalizedDifferential_transition (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y) :
    P.euclideanNormalizedDifferential hk i ((simonEuclideanChartCoords n hk).symm (p.val,x)) =
      (P.euclideanNormalizedDifferential hk j ((simonEuclideanChartCoords n hk).symm (p.val,y))).comp
        (simonAngularFrameChange n hk (fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x)) := by
  simp only [SimonPhysicalSlice.euclideanNormalizedDifferential, ContinuousLinearEquiv.apply_symm_apply]
  rw [E.fderiv_euclideanLinkChart_transition hk p hx hy he, ContinuousLinearMap.comp_assoc,
    simonAngularFrameChange_comp_angularDilation, ContinuousLinearMap.comp_assoc]

/-- The normalized Gram Jacobian divided by the reference Riemannian metric
density has the same value on every angular overlap. -/
theorem normalizedJacobian_div_chartDensity_eq (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y) :
    regularChartJacobian (P.euclideanNormalizedDifferential hk i ((simonEuclideanChartCoords n hk).symm (p.val,x))) /
        Real.sqrt (linkChartMetric (A.param i) x).det =
      regularChartJacobian (P.euclideanNormalizedDifferential hk j ((simonEuclideanChartCoords n hk).symm (p.val,y))) /
        Real.sqrt (linkChartMetric (A.param j) y).det := by
  have hm := chartDensity_eq_mul_transitionDet A hx hy he
  have ht : ‖(fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x).toLinearMap.det‖ ≠ 0 := by
    intro h
    rw [h,mul_zero] at hm
    exact (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne' hm
  rw [E.euclideanNormalizedDifferential_transition hk p hx hy he, regularChartJacobian_comp_source,
    det_simonAngularFrameChange, hm, mul_div_mul_right _ _ ht]

/-- The intrinsic area density agrees with the normalized Jacobian in any
chart that contains the angular point. -/
theorem physicalAreaDensity_param_of_mem_source (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {i : Fin A.count} {x : Vec l}
    (hx : x ∈ (A.param i).source) :
    P.physicalAreaDensity hk p.val (A.param i x) =
      regularChartJacobian (P.euclideanNormalizedDifferential hk i ((simonEuclideanChartCoords n hk).symm (p.val,x))) /
        Real.sqrt (linkChartMetric (A.param i) x).det := by
  obtain ⟨j,y,hy,he⟩ := (existsUnique_integrationCell A (A.param i x)).exists
  rw [← he, P.physicalAreaDensity_param hk p.val hy]
  exact E.normalizedJacobian_div_chartDensity_eq hk p hy.1 hx he

/-- Reassembling normalized area ratios using any precompact angular
partition gives the same intrinsic density as the original atlas. -/
theorem precompactAngularFunction_normalizedJacobian_eq (E : P.EmbeddedRegularSlice D smallness distortion)
    (D' : AnnularChartCover A) (hk : k = l+1) (p : SimonAnnularCenter n τ) :
    simonPrecompactAngularFunction D' (fun a x =>
      regularChartJacobian (P.euclideanNormalizedDifferential hk (D'.index a) ((simonEuclideanChartCoords n hk).symm (p.val,x))) /
        Real.sqrt (linkChartMetric (A.param (D'.index a)) x).det) = P.physicalAreaDensity hk p.val := by
  let g (i : Fin A.count) (x : Vec l) := regularChartJacobian
    (P.euclideanNormalizedDifferential hk i ((simonEuclideanChartCoords n hk).symm (p.val,x))) /
      Real.sqrt (linkChartMetric (A.param i) x).det
  funext θ
  obtain ⟨i,hi⟩ := A.covers θ
  have hx := (A.param i).map_target hi
  have h := (simonPrecompactAngularFunction_param_of_compatible D' g
    (fun _ _ _ _ ha hb he => E.normalizedJacobian_div_chartDensity_eq hk p ha hb he) hx).trans
    (E.physicalAreaDensity_param_of_mem_source hk p hx).symm
  rwa [(A.param i).right_inv hi] at h

/-- The intrinsic area density is the explicit moving-link Gram function
of the actual first jets in every angular chart containing the point. -/
theorem physicalAreaDensity_param_eq_jetDensity_of_mem_source (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {i : Fin A.count} {x : Vec l}
    (hx : x ∈ (A.param i).source) {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v) (hb : (P.gauge p.val).2 ∈ U) :
    P.physicalAreaDensity hk p.val (A.param i x) =
      simonSliceEuclideanJetDensity A v hk i x (P.gauge p.val).2
        (fderiv ℝ (fun z => (P.gauge z).1) p.val) (p.val.1 • fderiv ℝ (fun z => (P.gauge z).2) p.val)
        (P.dividedHeight p.val (A.param i x)) (fderiv ℝ (fun z => P.height z (A.param i x)) p.val)
        (fderiv ℝ (fun y => P.dividedHeight p.val (A.param i y)) x) / Real.sqrt (linkChartMetric (A.param i) x).det := by
  let T := simonEuclideanChartCoords n hk
  let z := T.symm (p.val,x)
  have hz : T z = (p.val,x) := T.apply_symm_apply _
  have hs : z ∈ simonEuclideanChartSource A n τ hk i := by
    change T z ∈ (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param i).source
    rw [hz]; exact ⟨p.property,hx⟩
  have hb' : (P.gauge (T z).1).2 ∈ U := by rwa [hz]
  have hraw := P.regularChartJacobian_euclideanLinkChart_eq hk i hs
  have hj := P.regularChartJacobian_euclideanLinkChart_eq_jetDensity hk i hU hm hs hb'
  dsimp only at hj
  rw [show simonEuclideanChartCoords n hk z = (p.val,x) from hz] at hraw hj
  rw [E.physicalAreaDensity_param_of_mem_source hk p hx]
  exact congrArg (· / Real.sqrt (linkChartMetric (A.param i) x).det)
    (mul_left_cancel₀ (pow_ne_zero _ p.property.1.1.ne') (hraw.symm.trans hj))

end SimonPhysicalSlice.EmbeddedRegularSlice
end Schauder.Analyticity
