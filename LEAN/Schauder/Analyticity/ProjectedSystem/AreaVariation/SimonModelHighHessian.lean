import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularRelativeFrameHessian
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaTaylor
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanModelFrameSmooth

/-! # Area Hessian along pure height variations of the model cone -/

namespace Schauder.Analyticity

open Set
open scoped InnerProductSpace

noncomputable section

variable {k l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scaled column velocities of the model cone for an undivided base derivative
and the ambient angular derivative of a divided normal height. -/
def simonModelHighFrameVelocity (hk : k = l+1) (h : Point n →L[ℝ] Vec d)
    (w : Vec l →L[ℝ] Vec d) (j : Fin (k+n)) : Vec (d+n) :=
  let z := simonEuclideanChartCoords n hk (EuclideanSpace.single j 1)
  (splitCoords d n).symm (h z.1 + w z.2, 0)

/-- The model frame varies affinely in the pure height slots at fixed label. -/
theorem simonSliceEuclideanJetFrame_pureHeight (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1) (i : Fin A.count) (x : Vec l)
    (q : Vec d) (h : Point n →L[ℝ] Vec d) (w : Vec l →L[ℝ] Vec d) (s : ℝ) :
    simonSliceEuclideanJetFrame A v hk i x 0 0 0 (s • q) (s • h) (s • w) =
      fun j => simonSliceEuclideanJetFrame A v hk i x 0 0 0 0 0 0 j +
        s • simonModelHighFrameVelocity hk h w j := by
  funext j
  have hP : (fun y => linkPolarNormalTransportAt (v 0) (A.param i y)) = fun _ => 1 := by
    funext y
    rw [hv, linkPolarNormalTransportAt_zero hsphere]
  have hθ (y : Vec l) : linkDirection (v 0) (A.param i y) = (A.param i y).val := by
    simp [hv,linkDirection,hsphere (A.param i y)]
  have hPx := congrFun hP x
  rw [simonSliceEuclideanJetFrame_zero_apply hsphere v hv]
  simp only [simonSliceEuclideanJetFrame, simonSliceBaseTangent, simonSliceAngularTangent,
    simonModelHighFrameVelocity, zero_apply, map_zero, zero_add, add_zero, hP, hPx,
    one_apply_eq_self, smul_apply,
    fderiv_fun_const, Pi.zero_apply, Prod.mk_add_mk, hθ,
    ← map_smul, ← map_add, Prod.smul_mk, smul_zero, smul_add]
  congr 2
  abel

/-- In the model height slots the covariant density equals the relative Gram
area of the affine frame with the ordinary angular derivative of the section. -/
theorem simonCovariantAreaFirstJetDensity_pureHeight_eq (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1) (i : Fin A.count)
    {x : Vec l} (hx : x ∈ (A.param i).source) (u : SmoothNormalSection A)
    (h : Point n →L[ℝ] Vec d) :
    let U := fun y => (u.val (A.param i y)).val
    let W := fderiv ℝ U x
    let P := (sphericalNormalFiber Γ (A.param i x)).starProjection
    let F := simonSliceEuclideanJetFrame A v hk i x 0 (0 : Point n →L[ℝ] Vec d) 0 0 0 0
    let H := simonModelHighFrameVelocity hk h W
    let G := Matrix.gram ℝ F
    ∀ s : ℝ, simonCovariantAreaFirstJetDensity A v hk i x
      (0,0,0,s • U x,s • h,s • P.comp W) =
      Real.sqrt (Matrix.gram ℝ (fun j => F j+s • H j)).det / Real.sqrt G.det := by
  intro U W P F H G
  let N := fun y => (sphericalNormalFiber Γ (A.param i y)).starProjection
  have hN : DifferentiableAt ℝ N x :=
    (A.contDiffAt_sphericalNormalProjection hsphere hx 1).differentiableAt (by decide)
  have hU : DifferentiableAt ℝ U x :=
    ((u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds hx)).differentiableAt (by decide)
  have hfix (y : Vec l) : N y (U y) = U y :=
    Submodule.starProjection_eq_self_iff.mpr (u.val _).property
  have hW (s : ℝ) : (fderiv ℝ N x).flip (s • U x) + s • P.comp W = s • W := by
    ext z : 1
    have hh := fderiv_fixed_projection hN hU hfix z
    change W z = (fderiv ℝ N x z) (U x) + P (W z) at hh
    simp only [map_smul, add_apply, smul_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, ← smul_add, ← hh]
  have hdet : G.det = (linkChartMetric (A.param i) x).det :=
    det_gram_simonSliceEuclideanJetFrame_zero hsphere v hv n hk i hx
  have he (s : ℝ) : simonCovariantAreaFirstJetDensity A v hk i x
      (0,0,0,s • U x,s • h,s • P.comp W) =
      Real.sqrt (Matrix.gram ℝ (fun j => F j+s • H j)).det / Real.sqrt G.det := by
    change simonSliceEuclideanJetDensity A v hk i x 0 0 0 _ _ ((fderiv ℝ N x).flip _ + _) / _ = _
    rw [hW, simonSliceEuclideanJetDensity, simonSliceEuclideanJetFrame_pureHeight hsphere v hv,
      hdet]
  exact he

/-- Relative area on a pure normal section has the affine-frame Hessian, including
the tangential derivatives of that section. The angular input to the covariant
density is its projected derivative, while the resulting Gram formula uses the
full ambient derivative. -/
theorem hasDerivAt_deriv_simonCovariantArea_pureHeight (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1) (i : Fin A.count)
    {x : Vec l} (hx : x ∈ (A.param i).source) (u : SmoothNormalSection A)
    (h : Point n →L[ℝ] Vec d) :
    let U := fun y => (u.val (A.param i y)).val
    let W := fderiv ℝ U x
    let P := (sphericalNormalFiber Γ (A.param i x)).starProjection
    let F := simonSliceEuclideanJetFrame A v hk i x 0 (0 : Point n →L[ℝ] Vec d) 0 0 0 0
    let H := simonModelHighFrameVelocity hk h W
    let G := Matrix.gram ℝ F
    let K : Matrix (Fin (k+n)) (Fin (k+n)) ℝ := fun a b => ⟪F a,H b⟫_ℝ + ⟪H a,F b⟫_ℝ
    let S := G⁻¹ * K
    HasDerivAt (deriv (fun t : ℝ => simonCovariantAreaFirstJetDensity A v hk i x
      (0,0,0,t • U x,t • h,t • P.comp W)))
      (S.trace^2/4 + (G⁻¹ * Matrix.gram ℝ H).trace - (S*S).trace/2) 0 := by
  intro U W P F H G K S
  rw [funext (simonCovariantAreaFirstJetDensity_pureHeight_eq hsphere v hv hk i hx u h)]
  exact hasDerivAt_deriv_relativeAffineFrameArea F H
    (det_gram_simonSliceEuclideanJetFrame_zero_pos hsphere v hv n hk i hx)

end

end Schauder.Analyticity
