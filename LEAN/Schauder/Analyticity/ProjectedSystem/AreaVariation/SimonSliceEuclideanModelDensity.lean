import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanJetDensity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanModelMetric

/-! # The intrinsic reference density of the zero Simon slice jet -/

namespace Schauder.Analyticity

open Set
open scoped InnerProductSpace

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- With a constant link label and all derivative slots zero, the cone density
squared is the Gram determinant of the deformed spherical link. -/
theorem det_gram_simonSliceEuclideanJetFrame_constantLabel
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ) (b : E)
    (n : ℕ) (hk : k = l+1) (i : Fin A.count) (x : Vec l) :
    let f := fun y => linkDirection (v b) (A.param i y)
    (Matrix.gram ℝ (simonSliceEuclideanJetFrame A v hk i x b
      (0 : Point n →L[ℝ] Vec d) 0 0 0 0)).det =
      (Matrix.gram ℝ (fun j : Fin l => fderiv ℝ f x (EuclideanSpace.single j 1))).det := by
  intro f
  let T := simonEuclideanChartCoords n hk
  let θ := f x
  let D := fderiv ℝ f x
  let base := ContinuousLinearMap.fst ℝ (Point n) (Vec l)
  let radial := (ContinuousLinearMap.fst ℝ ℝ (Vec n)).comp base
  let axial := (ContinuousLinearMap.snd ℝ ℝ (Vec n)).comp base
  let angular := ContinuousLinearMap.snd ℝ (Point n) (Vec l)
  let L₀ := (radial.smulRight θ + D.comp angular).prod axial
  let L := (splitCoords d n).symm.toContinuousLinearMap.comp (L₀.comp T.toContinuousLinearMap)
  let S := (ContinuousLinearMap.id ℝ (Point n)).prodMap (D.adjoint.comp D)
  have hL (u : Vec (k+n)) :
      L u = (splitCoords d n).symm ((T u).1.1 • θ + D (T u).2, (T u).1.2) := rfl
  have hS (u : Point n × Vec l) : S u = (u.1, D.adjoint (D u.2)) := rfl
  have hframe :
      simonSliceEuclideanJetFrame A v hk i x b (0 : Point n →L[ℝ] Vec d) 0 0 0 0 =
        (fun j : Fin (k+n) => L (EuclideanSpace.single j 1)) := by
    funext j
    rw [hL]
    simp only [simonSliceEuclideanJetFrame, simonSliceBaseTangent, simonSliceAngularTangent,
      zero_apply, map_zero, zero_add, add_zero, Prod.mk_add_mk, T, θ, D, f]
  have hnorm (y : Vec l) : ‖f y‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using
      linkDirection_mem_sphere (v b) (A.param i y) (hsphere _)
  have horth (u : Vec l) : ⟪θ,D u⟫_ℝ = 0 := by
    by_cases hd : DifferentiableAt ℝ f x
    · have hc : (fun y => ‖f y‖ ^ 2) = fun _ => (1 : ℝ) := funext fun y => by rw [hnorm,one_pow]
      have h := congrArg (fun L : Vec l →L[ℝ] ℝ => L u) hd.hasFDerivAt.norm_sq.fderiv
      rw [hc,(hasFDerivAt_const (x := x) (1 : ℝ)).fderiv,zero_apply,
        two_nsmul,add_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply] at h
      change ⟪f x,fderiv ℝ f x u⟫_ℝ = 0
      linarith
    · change ⟪_,fderiv ℝ f x u⟫_ℝ = 0
      rw [fderiv_zero_of_not_differentiableAt hd,zero_apply,inner_zero_right]
  have horth' (u : Vec l) : ⟪D u,θ⟫_ℝ = 0 := (real_inner_comm _ _).trans (horth u)
  have hθ : ⟪θ,θ⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    rw [show ‖θ‖ = 1 from hnorm x, one_pow]
  have hadj : L.adjoint.comp L = T.symm.toContinuousLinearMap.comp (S.comp T.toContinuousLinearMap) := by
    ext u : 1
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, hL u, hL w,
      inner_splitCoords_symm]
    change _ = ⟪T.symm (S (T u)), w⟫_ℝ
    rw [inner_simonEuclideanChartCoords n hk]
    change _ = (T (T.symm (S (T u)))).1.1 * (T w).1.1 +
      ⟪(T (T.symm (S (T u)))).1.2, (T w).1.2⟫_ℝ +
      ⟪(T (T.symm (S (T u)))).2, (T w).2⟫_ℝ
    rw [T.apply_symm_apply, hS, ContinuousLinearMap.adjoint_inner_left]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      horth, horth', hθ, mul_one, mul_zero, add_zero, zero_add]
    ring
  have hdet : (L.adjoint.comp L).det = (D.adjoint.comp D).det := by
    rw [hadj]
    change LinearMap.det ((T.symm.toLinearEquiv : (Point n × Vec l) →ₗ[ℝ] Vec (k+n)) ∘ₗ
      S.toLinearMap ∘ₗ (T.toLinearEquiv : Vec (k+n) →ₗ[ℝ] (Point n × Vec l))) = _
    calc
      _ = S.toLinearMap.det := by
        simpa only [ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm] using
          LinearMap.det_conj S.toLinearMap T.toLinearEquiv.symm
      _ = _ := by
        change (LinearMap.prodMap (LinearMap.id : Point n →ₗ[ℝ] Point n)
          (D.adjoint.comp D).toLinearMap).det = _
        rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  have hgramL := L.toLinearMap.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin (k+n)) ℝ)
  have hgramD := D.toLinearMap.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin l) ℝ)
  simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, RCLike.ofReal_real_eq_id,
    id_eq] at hgramL hgramD
  have hsqL : L.normDet ^ 2 = (L.adjoint.comp L).det := L.normDet_sq
  have hsqD : D.normDet ^ 2 = (D.adjoint.comp D).det := D.normDet_sq
  rw [hframe]
  exact hgramL.symm.trans (hsqL.trans (hdet.trans (hsqD.symm.trans hgramD)))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- At the zero jet the area Gram determinant is the link metric determinant.
The radial direction and axial identity contribute unit blocks, and orthogonality
of the radial vector to the link tangent removes their cross terms. -/
theorem det_gram_simonSliceEuclideanJetFrame_zero
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ) (hv₀ : v 0 = 0)
    (n : ℕ) (hk : k = l+1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    (Matrix.gram ℝ (simonSliceEuclideanJetFrame A v hk i x (0 : E)
      (0 : Point n →L[ℝ] Vec d) 0 0 0 0)).det = (linkChartMetric (A.param i) x).det := by
  have hΘ (y : Vec l) : linkDirection (v 0) (A.param i y) = (A.param i y).val := by
    simp [hv₀, linkDirection, hsphere (A.param i y)]
  have hm : Matrix.gram ℝ (fun j : Fin l => fderiv ℝ (fun y => (A.param i y).val) x (EuclideanSpace.single j 1)) =
      linkChartMetric (A.param i) x := by ext j a; rfl
  rw [← hm]
  simpa only [hΘ] using det_gram_simonSliceEuclideanJetFrame_constantLabel hsphere v (0 : E) n hk i x

/-- The density at an arbitrary constant link label is precisely the
angular chart Jacobian of that deformed link. -/
theorem simonSliceEuclideanJetDensity_constantLabel
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ) (b : E)
    (n : ℕ) (hk : k = l+1) (i : Fin A.count) (x : Vec l) :
    simonSliceEuclideanJetDensity A v hk i x b (0 : Point n →L[ℝ] Vec d) 0 0 0 0 =
      regularChartJacobian (fderiv ℝ (fun y => linkDirection (v b) (A.param i y)) x) :=
  congrArg Real.sqrt (det_gram_simonSliceEuclideanJetFrame_constantLabel hsphere v b n hk i x)

/-- The zero-jet frame has strictly positive Gram determinant, since the link
chart differential is injective. -/
theorem det_gram_simonSliceEuclideanJetFrame_zero_pos
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ) (hv₀ : v 0 = 0)
    (n : ℕ) (hk : k = l+1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    0 < (Matrix.gram ℝ (simonSliceEuclideanJetFrame A v hk i x (0 : E)
      (0 : Point n →L[ℝ] Vec d) 0 0 0 0)).det := by
  rw [det_gram_simonSliceEuclideanJetFrame_zero hsphere v hv₀ n hk i hx]
  exact Real.sqrt_pos.mp (regularChartJacobian_pos _ (A.regular_param i x hx))

/-- The zero-jet column vectors are linearly independent in every regular
link chart. -/
theorem linearIndependent_simonSliceEuclideanJetFrame_zero
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ) (hv₀ : v 0 = 0)
    (n : ℕ) (hk : k = l+1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    LinearIndependent ℝ (simonSliceEuclideanJetFrame A v hk i x (0 : E)
      (0 : Point n →L[ℝ] Vec d) 0 0 0 0) :=
  Matrix.det_gram_ne_zero_iff_linearIndependent.mp
    (det_gram_simonSliceEuclideanJetFrame_zero_pos hsphere v hv₀ n hk i hx).ne'

/-- The density at the reference cone is its link Riemannian area density. -/
theorem simonSliceEuclideanJetDensity_zero_eq_linkChartDensity
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ) (hv₀ : v 0 = 0)
    (n : ℕ) (hk : k = l+1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    simonSliceEuclideanJetDensity A v hk i x (0 : E) (0 : Point n →L[ℝ] Vec d) 0 0 0 0 =
      Real.sqrt (linkChartMetric (A.param i) x).det := by
  unfold simonSliceEuclideanJetDensity
  rw [det_gram_simonSliceEuclideanJetFrame_zero hsphere v hv₀ n hk i hx]

/-- Relative to link Riemannian area, the zero-jet density is one. -/
theorem simonSliceEuclideanJetDensity_zero_div_linkChartDensity
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ) (hv₀ : v 0 = 0)
    (n : ℕ) (hk : k = l+1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    simonSliceEuclideanJetDensity A v hk i x (0 : E) (0 : Point n →L[ℝ] Vec d) 0 0 0 0 /
      Real.sqrt (linkChartMetric (A.param i) x).det = 1 := by
  rw [simonSliceEuclideanJetDensity_zero_eq_linkChartDensity hsphere v hv₀ n hk i hx]
  exact div_self (regularChartJacobian_pos _ (A.regular_param i x hx)).ne'

end

end Schauder.Analyticity
