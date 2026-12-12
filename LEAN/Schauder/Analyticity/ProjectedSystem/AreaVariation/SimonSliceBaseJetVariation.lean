import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanJetDensity
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTest

/-! # Variation of the normalized Jacobian in a single base column -/

namespace Schauder.Analyticity

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)}

theorem regularChartJacobian_comp_simonEuclideanAngularDilation
    (hk : k = l+1) {r : ℝ} (hr : 0 ≤ r) (L : Vec (k+n) →L[ℝ] Vec (d+n)) :
    regularChartJacobian (L.comp (simonEuclideanAngularDilation n hk r)) =
      r ^ l * regularChartJacobian L := by
  rw [regularChartJacobian_eq_normDet, regularChartJacobian_eq_normDet]
  change (L.toLinearMap ∘ₗ (simonEuclideanAngularDilation n hk r).toLinearMap).normDet = _
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ rfl, LinearMap.normDet_eq_norm_det,
    det_simonEuclideanAngularDilation, norm_pow, Real.norm_of_nonneg hr, mul_comm]

/-- Dividing the angular block of the source by a nonzero radius is reversed
by multiplying just that block by radius. -/
theorem comp_simonEuclideanAngularDilation_inv
    (hk : k = l+1) {r : ℝ} (hr : r ≠ 0) (L : Vec (k+n) →L[ℝ] Vec (d+n)) :
    (L.comp (simonEuclideanAngularDilation n hk r⁻¹)).comp
      (simonEuclideanAngularDilation n hk r) = L := by
  ext w : 1
  change L (simonEuclideanAngularDilation n hk r⁻¹ (simonEuclideanAngularDilation n hk r w)) = L w
  congr 1
  apply (simonEuclideanChartCoords n hk).injective
  rw [simonEuclideanChartCoords_angularDilation_apply, simonEuclideanChartCoords_angularDilation_apply,
    smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- A base-column variation is unaffected by rescaling angular directions. -/
theorem simonTranslationFrameVariation_comp_angularDilation
    (hk : k = l+1) (w : Vec d) (j : Fin (n+1)) (r : ℝ) :
    (simonTranslationFrameVariation hk w j).comp (simonEuclideanAngularDilation n hk r) =
      simonTranslationFrameVariation hk w j := by
  ext u : 1
  change (simonBaseCoordinate n j ((simonEuclideanChartCoords n hk)
      (simonEuclideanAngularDilation n hk r u)).1) • (splitCoords d n).symm (w,0) =
    (simonBaseCoordinate n j ((simonEuclideanChartCoords n hk) u).1) • (splitCoords d n).symm (w,0)
  rw [simonEuclideanChartCoords_angularDilation_apply]

set_option synthInstance.maxHeartbeats 100000 in
/-- Differentiating a normalized frame in an unchanged base direction removes
the radial factor and the reference chart density from the raw flux. -/
theorem hasDerivAt_regularChartJacobian_affineNormalizedFrame
    (hk : k = l+1) {r : ℝ} (hr : 0 < r) (L W : Vec (k+n) →L[ℝ] Vec (d+n))
    (hW : W.comp (simonEuclideanAngularDilation n hk r) = W)
    (hRank : Function.Injective (L.comp (simonEuclideanAngularDilation n hk r))) (m : ℝ) :
    HasDerivAt (fun s : ℝ => regularChartJacobian (L + s • W) / m)
      (fderiv ℝ regularChartJacobian (L.comp (simonEuclideanAngularDilation n hk r)) W /
        (r ^ l * m)) 0 := by
  let F := L.comp (simonEuclideanAngularDilation n hk r)
  let f (s : ℝ) := F + s • W
  have hline : HasDerivAt f W 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add F
  have hzero : f 0 = F := by
    ext u : 1
    change F u + (0 : ℝ) • W u = F u
    rw [zero_smul ℝ, add_zero]
  have hF : HasFDerivAt regularChartJacobian (fderiv ℝ regularChartJacobian F) (f 0) := by
    rw [hzero]
    exact (analyticAt_regularChartJacobian hRank).differentiableAt.hasFDerivAt
  have hraw : HasDerivAt (fun s : ℝ => regularChartJacobian (F + s • W))
      (fderiv ℝ regularChartJacobian F W) 0 := by
    change HasDerivAt (regularChartJacobian ∘ f) _ 0
    exact hF.comp_hasDerivAt 0 hline
  have heq : (fun s : ℝ => regularChartJacobian (L + s • W) / m) =
      fun s => regularChartJacobian (F + s • W) / (r ^ l * m) := by
    funext s
    have hcomp : (L + s • W).comp (simonEuclideanAngularDilation n hk r) = F + s • W := by
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, hW]
    rw [← hcomp, regularChartJacobian_comp_simonEuclideanAngularDilation hk hr.le,
      mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')]
  rw [heq]
  exact hraw.div_const _

section Center

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem simonSliceBaseTangent_add_center
    (v : E → NormalSection Γ) (θ : Γ) (β : E) (a b : Vec d) (t : E) (q w : Vec d) (u : Point n) :
    simonSliceBaseTangent v θ β (a+b) t q w u =
      simonSliceBaseTangent v θ β a t q w u + (b,0) := by
  apply Prod.ext
  · change (a+b) + _ + _ + _ + _ = a + _ + _ + _ + _ + b
    abel
  · exact (add_zero u.2).symm

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- Varying only the independent center jet adds the corresponding translation
column to every Euclidean frame vector. -/
theorem simonSliceEuclideanJetFrame_add_translationColumn
    (A : LinkAtlas l Γ) (v : E → NormalSection Γ)
    (hk : k = l+1) (i : Fin A.count) (x : Vec l) (β : E)
    (a : Point n →L[ℝ] Vec d) (t : Point n →L[ℝ] E) (q : Vec d)
    (h : Point n →L[ℝ] Vec d) (w : Vec l →L[ℝ] Vec d)
    (j : Fin (n+1)) (u : Vec d) (s : ℝ) (b : Fin (k+n)) :
    simonSliceEuclideanJetFrame A v hk i x β
        (a + s • (simonBaseCoordinate n j).smulRight u) t q h w b =
      simonSliceEuclideanJetFrame A v hk i x β a t q h w b +
        s • simonTranslationFrameVariation hk u j (EuclideanSpace.single b 1) := by
  let z := EuclideanSpace.single b (1 : ℝ)
  let z' := simonEuclideanChartCoords n hk z
  let X := (splitCoords d n).symm
  let U := simonSliceBaseTangent v (A.param i x) β (a z'.1) (t z'.1) q (h z'.1) z'.1
  let V := simonSliceAngularTangent (n := n) A v i x β q (w z'.2) z'.2
  change X (simonSliceBaseTangent v (A.param i x) β
      ((a + s • (simonBaseCoordinate n j).smulRight u) z'.1) (t z'.1) q (h z'.1) z'.1 + V) =
    X (U + V) + s • ((simonBaseCoordinate n j z'.1) • X (u,0))
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [simonSliceBaseTangent_add_center, add_right_comm, map_add]
  have hpert : (s • ((simonBaseCoordinate n j z'.1) • (u,0) : Vec d × Vec n)) =
      (s • ((simonBaseCoordinate n j z'.1) • u), 0) := by
    simp only [Prod.smul_mk, smul_zero]
  rw [← hpert, map_smul, map_smul]

end Center

end

end Schauder.Analyticity
