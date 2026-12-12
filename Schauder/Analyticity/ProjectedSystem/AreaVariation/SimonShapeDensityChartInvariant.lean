import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonAreaDensityChartInvariant
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonShapeCurrent

/-! # Chart independence of a physical first-variation density -/

namespace Schauder.Analyticity

set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000

open Filter Metric Set
open scoped Topology ContDiff

/-- The derivative of the unsigned Jacobian in any frame direction changes
by the same absolute determinant as the Jacobian. -/
theorem fderiv_regularChartJacobian_comp_source {N D : ℕ}
    (L W : Vec N →L[ℝ] Vec D) (H : Vec N →L[ℝ] Vec N)
    (hL : Function.Injective L) (hLH : Function.Injective (L.comp H)) :
    fderiv ℝ regularChartJacobian (L.comp H) (W.comp H) =
      fderiv ℝ regularChartJacobian L W * ‖H.toLinearMap.det‖ := by
  have hd (T V : Vec N →L[ℝ] Vec D) (hi : Function.Injective T) :
      HasDerivAt (fun t : ℝ => regularChartJacobian (T+t•V))
        (fderiv ℝ regularChartJacobian T V) 0 := by
    have hline : HasDerivAt (fun t : ℝ => T + t • V) V 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add T
    have hJ : HasFDerivAt regularChartJacobian (fderiv ℝ regularChartJacobian T) (T + (0 : ℝ) • V) := by
      have hz : T + (0 : ℝ) • V = T := by
        ext u : 1
        change T u + (0 : ℝ) • V u = T u
        rw [zero_smul ℝ, add_zero]
      rw [hz]
      exact (analyticAt_regularChartJacobian hi).differentiableAt.hasFDerivAt
    exact hJ.comp_hasDerivAt 0 hline
  apply (hd (L.comp H) (W.comp H) hLH).unique
  apply ((hd L W hL).mul_const ‖H.toLinearMap.det‖).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  change regularChartJacobian (L.comp H + t • W.comp H) = regularChartJacobian (L + t • W) * _
  rw [← regularChartJacobian_comp_source, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp]

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

theorem simonShapeFrameVariation_transition (hk : k = l+1) (W : Point n → Γ → Vec (d+n))
    {i j : Fin A.count} {x y : Vec l} (p : Point n)
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y)
    (hW : DifferentiableAt ℝ (simonEuclideanVelocity A hk j W) ((simonEuclideanChartCoords n hk).symm (p,y)))
    (a : Fin ((n+1)+1)) :
    simonShapeFrameVariation hk (simonEuclideanVelocity A hk i W) a ((simonEuclideanChartCoords n hk).symm (p,x)) =
      (simonShapeFrameVariation hk (simonEuclideanVelocity A hk j W) a ((simonEuclideanChartCoords n hk).symm (p,y))).comp
        (simonAngularFrameChange n hk (fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x)) := by
  induction a using Fin.cases with
  | zero => exact fderiv_simonEuclideanVelocity_transition A hk W p hx hy he hW
  | succ b =>
    let T := simonEuclideanChartCoords n hk
    let H := fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x
    ext u : 1
    change simonBaseCoordinate n b (T u).1 • W (T (T.symm (p,x))).1 (A.param i (T (T.symm (p,x))).2) =
      simonBaseCoordinate n b (T (simonAngularFrameChange n hk H u)).1 •
        W (T (T.symm (p,y))).1 (A.param j (T (T.symm (p,y))).2)
    rw [T.apply_symm_apply, T.apply_symm_apply, show T (simonAngularFrameChange n hk H u) = _ from
      simonEuclideanChartCoords_frameChange hk H u, he]

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- For any smooth physical velocity the signed source and all flux
components, relative to the link volume density, agree in overlapping charts. -/
theorem shapeCoefficient_div_chartDensity_eq (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (W : Point n → Γ → Vec (d+n)) (p : SimonAnnularCenter n τ)
    {i j : Fin A.count} {x y : Vec l} (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source)
    (he : A.param i x = A.param j y)
    (hW : DifferentiableAt ℝ (simonEuclideanVelocity A hk j W) ((simonEuclideanChartCoords n hk).symm (p.val,y)))
    (a : Fin ((n+1)+1)) :
    P.shapeCoefficient hk W i a (p.val,x) / Real.sqrt (linkChartMetric (A.param i) x).det =
      P.shapeCoefficient hk W j a (p.val,y) / Real.sqrt (linkChartMetric (A.param j) y).det := by
  let T := simonEuclideanChartCoords n hk
  have hi (b : Fin A.count) (u : Vec l) (hu : u ∈ (A.param b).source) :
      Function.Injective (fderiv ℝ (P.euclideanLinkChart hk b) (T.symm (p.val,u))) := by
    apply (P.euclideanLinkChart_smooth_fullRank hk b (E.smooth_immersion b) _).2
    change T (T.symm (p.val,u)) ∈ (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param b).source
    rw [T.apply_symm_apply]; exact ⟨p.property,hu⟩
  have hL := E.fderiv_euclideanLinkChart_transition hk p hx hy he
  have hhi := hi i x hx
  rw [show fderiv ℝ (P.euclideanLinkChart hk i) (T.symm (p.val,x)) = _ from hL] at hhi
  have hm := chartDensity_eq_mul_transitionDet A hx hy he
  have ht : ‖(fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x).toLinearMap.det‖ ≠ 0 := by
    intro h; rw [h,mul_zero] at hm
    exact (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne' hm
  dsimp only [SimonPhysicalSlice.shapeCoefficient]
  rw [hL, simonShapeFrameVariation_transition hk W p.val hx hy he hW a, fderiv_regularChartJacobian_comp_source _ _ _ (hi j y hy) hhi,
    det_simonAngularFrameChange, hm, mul_div_mul_right _ _ ht]

end SimonPhysicalSlice.EmbeddedRegularSlice
end Schauder.Analyticity
