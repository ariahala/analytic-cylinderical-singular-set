import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalSliceTangentVectors
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonEuclideanSupportChart
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartLinearJacobian

/-! # The radius-normalized frame of the Euclidean Simon chart -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The Euclidean source endomorphism that dilates just the angular block. -/
def simonEuclideanAngularDilation (n : ℕ) (hk : k = l+1) (a : ℝ) :
    Vec (k+n) →L[ℝ] Vec (k+n) :=
  let T := simonEuclideanChartCoords n hk
  let D := (ContinuousLinearMap.id ℝ (Point n)).prodMap (a • ContinuousLinearMap.id ℝ (Vec l))
  T.symm.toContinuousLinearMap.comp (D.comp T.toContinuousLinearMap)

theorem simonEuclideanChartCoords_angularDilation_apply
    (hk : k = l+1) (a : ℝ) (u : Vec (k+n)) :
    simonEuclideanChartCoords n hk (simonEuclideanAngularDilation n hk a u) =
      ((simonEuclideanChartCoords n hk u).1, a • (simonEuclideanChartCoords n hk u).2) := by
  let T := simonEuclideanChartCoords n hk
  change T (T.symm _) = _
  rw [T.apply_symm_apply]
  rfl

/-- The determinant of the angular block dilation is the radius to the link
dimension. The continuous coordinate equivalence preserves this determinant. -/
theorem det_simonEuclideanAngularDilation (n : ℕ) (hk : k = l+1) (a : ℝ) :
    (simonEuclideanAngularDilation n hk a).toLinearMap.det = a ^ l := by
  let T := simonEuclideanChartCoords n hk
  let D := (ContinuousLinearMap.id ℝ (Point n)).prodMap (a • ContinuousLinearMap.id ℝ (Vec l))
  change LinearMap.det ((T.symm.toLinearEquiv : (Point n × Vec l) →ₗ[ℝ] Vec (k+n)) ∘ₗ
    D.toLinearMap ∘ₗ (T.toLinearEquiv : Vec (k+n) →ₗ[ℝ] (Point n × Vec l))) = _
  calc
    _ = D.toLinearMap.det := by
      simpa only [ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm] using
        LinearMap.det_conj D.toLinearMap T.toLinearEquiv.symm
    _ = _ := by
      change (LinearMap.prodMap (LinearMap.id : Point n →ₗ[ℝ] Point n)
        (a • (LinearMap.id : Vec l →ₗ[ℝ] Vec l))).det = _
      rw [LinearMap.det_prodMap, LinearMap.det_smul]
      simp [Vec]

section Physical

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The Euclidean chart differential with the angular columns divided by the
physical radius. Its Gram determinant gives the density after removing the
usual conical volume factor. -/
def euclideanNormalizedDifferential (hk : k = l+1) (i : Fin A.count) (z : Vec (k+n)) :
    Vec (k+n) →L[ℝ] Vec (d+n) :=
  (fderiv ℝ (P.euclideanLinkChart hk i) z).comp
    (simonEuclideanAngularDilation n hk (simonEuclideanChartCoords n hk z).1.1⁻¹)

set_option synthInstance.maxHeartbeats 100000 in
/-- The Euclidean normalized differential is the formula made of the actual
base column and the angular column, in the same coordinate equivalences as
the physical chart. -/
theorem euclideanNormalizedDifferential_apply
    (hk : k = l+1) (i : Fin A.count)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    {z : Vec (k+n)} (hz : z ∈ simonEuclideanChartSource A n τ hk i)
    (hb : (P.gauge (simonEuclideanChartCoords n hk z).1).2 ∈ U) (w : Vec (k+n)) :
    let p := (simonEuclideanChartCoords n hk z).1
    let x := (simonEuclideanChartCoords n hk z).2
    let u := (simonEuclideanChartCoords n hk w).1
    let ξ := (simonEuclideanChartCoords n hk w).2
    (P.euclideanNormalizedDifferential hk i z) w = (splitCoords d n).symm
      (simonSliceBaseTangent v (A.param i x) (P.gauge p).2
        (fderiv ℝ (fun y => (P.gauge y).1) p u) (p.1 • fderiv ℝ (fun y => (P.gauge y).2) p u)
        (P.dividedHeight p (A.param i x)) (fderiv ℝ (fun y => P.height y (A.param i x)) p u) u +
      simonSliceAngularTangent A v i x (P.gauge p).2 (P.dividedHeight p (A.param i x))
        (fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x ξ) ξ) := by
  intro p x u ξ
  let T := simonEuclideanChartCoords n hk
  let E := (splitCoords d n).symm
  let F := fun w : Point n × Vec l => simonSlicePoint v P.height P.gauge w.1 (A.param i w.2)
  have hp := simonBase_subset_iUnion_physicalAnnularBaseBall τ hz.1
  have hr : p.1 ≠ 0 := hz.1.1.1.ne'
  change (fderiv ℝ ((E ∘ F) ∘ T) z) (simonEuclideanAngularDilation n hk p.1⁻¹ w) = _
  rw [T.comp_right_fderiv, E.comp_fderiv]
  change E (fderiv ℝ F (p,x) (T (simonEuclideanAngularDilation n hk p.1⁻¹ w))) = _
  rw [show T (simonEuclideanAngularDilation n hk p.1⁻¹ w) = (u,p.1⁻¹ • ξ) from
    simonEuclideanChartCoords_angularDilation_apply hk p.1⁻¹ w]
  change E ((fderiv ℝ (fun z : Point n × Vec l =>
    simonSlicePoint v P.height P.gauge z.1 (A.param i z.2)) (p,x)) (u,p.1⁻¹ • ξ)) = _
  rw [P.fderiv_simonSlicePoint_chart_apply hU hmodel i (p := p) (x := x) hp hz.2 hb]
  have hang :
      simonSliceAngularTangent (n := n) A v i x (P.gauge p).2 (P.dividedHeight p (A.param i x))
          (fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x (p.1⁻¹ • ξ)) (p.1⁻¹ • ξ) =
        p.1⁻¹ • simonSliceAngularTangent (n := n) A v i x (P.gauge p).2 (P.dividedHeight p (A.param i x))
          (fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x ξ) ξ := by
    simp only [simonSliceAngularTangent, map_smul, smul_apply, smul_add, Prod.smul_mk, smul_zero]
  rw [hang, smul_smul, mul_inv_cancel₀ hr, one_smul]

/-- The Jacobian of the actual Euclidean chart factors into the conical power
of the radius and the Jacobian of the normalized differential. -/
theorem regularChartJacobian_euclideanLinkChart_eq
    (hk : k = l+1) (i : Fin A.count) {z : Vec (k+n)}
    (hz : z ∈ simonEuclideanChartSource A n τ hk i) :
    regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) z) =
      (simonEuclideanChartCoords n hk z).1.1 ^ l *
        regularChartJacobian (P.euclideanNormalizedDifferential hk i z) := by
  let r := (simonEuclideanChartCoords n hk z).1.1
  let L := fderiv ℝ (P.euclideanLinkChart hk i) z
  have hr : 0 < r := hz.1.1.1
  have hcomp : (P.euclideanNormalizedDifferential hk i z).comp
      (simonEuclideanAngularDilation n hk r) = L := by
    ext w : 1
    change L (simonEuclideanAngularDilation n hk r⁻¹ (simonEuclideanAngularDilation n hk r w)) = L w
    congr 1
    apply (simonEuclideanChartCoords n hk).injective
    rw [simonEuclideanChartCoords_angularDilation_apply, simonEuclideanChartCoords_angularDilation_apply,
      smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  change regularChartJacobian L = r ^ l * _
  rw [← hcomp, regularChartJacobian_eq_normDet, regularChartJacobian_eq_normDet]
  change ((P.euclideanNormalizedDifferential hk i z).toLinearMap ∘ₗ
      (simonEuclideanAngularDilation n hk r).toLinearMap).normDet = _
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ rfl, LinearMap.normDet_eq_norm_det,
    det_simonEuclideanAngularDilation, norm_pow, Real.norm_of_nonneg hr.le, mul_comm]

end SimonPhysicalSlice

end Physical

end

end Schauder.Analyticity
