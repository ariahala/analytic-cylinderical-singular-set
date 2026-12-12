import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHighHessian
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHighAngularHessian
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHighFrameBlocks
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHorizontalFrameGeometry

/-! # The normal index form of the actual model cone density -/

namespace Schauder.Analyticity

open scoped InnerProductSpace
open private inner_radial_normal from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraph

noncomputable section

variable {k l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual pure-height density agrees at every parameter value with relative
area in the adapted frame. The base-column speeds are arbitrary horizontal vectors. -/
theorem simonCovariantArea_modelHeight_adapted (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1) (i : Fin A.count)
    (p : (A.param i).source) (u : SmoothNormalSection A) (h : Point n →L[ℝ] Vec d) :
    let U := fun y => (u.val (A.param i y)).val
    let W := fderiv ℝ U p.val
    let P := (sphericalNormalFiber Γ (A.param i p.val)).starProjection
    let X := fderiv ℝ (fun y => (A.param i y).val) p.val
    let F := simonModelSplitFrame n (A.param i p.val).val X
    let H := simonModelBaseAngularSpeed h W
    ∀ t : ℝ, simonCovariantAreaFirstJetDensity A v hk i p.val
      (0,0,0,t • U p.val,t • h,t • P.comp W) =
      Real.sqrt (Matrix.gram ℝ (fun j => F j+t • H j)).det / Real.sqrt (Matrix.gram ℝ F).det := by
  intro U W P X F H
  let θ := (A.param i p.val).val
  let e (a : Fin l) := EuclideanSpace.single a (1:ℝ)
  let T := simonEuclideanChartCoords n hk
  let sp := (splitCoords d n).symm
  let π := ContinuousLinearMap.fst ℝ (Point n) (Vec l)
  let σ := ContinuousLinearMap.snd ℝ (Point n) (Vec l)
  let rad := (ContinuousLinearMap.fst ℝ ℝ (Vec n)).comp π
  let ax := (ContinuousLinearMap.snd ℝ ℝ (Vec n)).comp π
  let L (t : ℝ) := sp.toContinuousLinearMap.comp
    (((rad.smulRight θ + X.comp σ + t • (h.comp π + W.comp σ)).prod ax).comp T.toContinuousLinearMap)
  have hL (t : ℝ) (z : Vec (k+n)) : L t z = sp
      ((T z).1.1 • θ + X (T z).2 + t • (h (T z).1 + W (T z).2),(T z).1.2) := rfl
  have hF (t : ℝ) : (fun j => simonSliceEuclideanJetFrame A v hk i p.val 0
      (0 : Point n →L[ℝ] Vec d) 0 0 0 0 j + t • simonModelHighFrameVelocity hk h W j) =
      fun j => L t (EuclideanSpace.single j 1) := by
    funext j
    rw [simonSliceEuclideanJetFrame_zero_apply hsphere v hv,hL]
    simp only [simonModelHighFrameVelocity,← map_smul,← map_add,Prod.smul_mk,Prod.mk_add_mk,
      smul_zero,add_zero]
    rfl
  have hjac (t : ℝ) : regularChartJacobian (L t) = Real.sqrt (Matrix.gram ℝ (fun j => F j+t • H j)).det := by
    have hJ := regularChartJacobian_sq_eq_simonBaseAngularGram hk (L t)
    have hs : (Sum.elim (fun j => L t (T.symm (coordDir n j,0))) (fun a => L t (T.symm (0,e a)))) =
        fun j => F j+t • H j := by
      funext j
      cases j <;> simp only [Sum.elim_inl,Sum.elim_inr,hL,T.apply_symm_apply,F,H,simonModelSplitFrame,simonModelBaseAngularSpeed,
        map_zero,zero_add,add_zero,Prod.fst_zero,Prod.snd_zero,zero_smul, ← map_smul, ← map_add,
        Prod.smul_mk, Prod.mk_add_mk,smul_zero,add_zero] <;> rfl
    change (regularChartJacobian (L t))^2 = (Matrix.gram ℝ _).det at hJ
    rw [hs] at hJ
    rw [← hJ]
    exact (Real.sqrt_sq (show 0 ≤ regularChartJacobian (L t) from Real.sqrt_nonneg _)).symm
  have he (t : ℝ) : simonCovariantAreaFirstJetDensity A v hk i p.val
      (0,0,0,t • U p.val,t • h,t • P.comp W) =
      Real.sqrt (Matrix.gram ℝ (fun j => F j+t • H j)).det / Real.sqrt (Matrix.gram ℝ F).det := by
    rw [simonCovariantAreaFirstJetDensity_pureHeight_eq hsphere v hv hk i p.property u h t]
    have hbase := hF 0
    simp only [zero_smul,add_zero] at hbase
    change simonSliceEuclideanJetFrame A v hk i p.val 0 (0 : Point n →L[ℝ] Vec d) 0 0 0 0 = _ at hbase
    rw [hF,hbase]
    change regularChartJacobian (L t) / regularChartJacobian (L 0) = _
    rw [hjac,hjac]
    simp
  exact he

/-- For a normal base derivative and a smooth divided normal height, the
second derivative of the actual relative density at the model is the squared
base speed plus the angular connection energy minus the curvature potential. -/
theorem hasDerivAt_deriv_simonModelHighIndex (hmin : is_minimal_spherical_link A)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1) (i : Fin A.count)
    (p : (A.param i).source) (u : SmoothNormalSection A) (h : Point n →L[ℝ] Vec d)
    (hh : ∀ j, h (coordDir n j) ∈ sphericalNormalFiber Γ (A.param i p.val)) :
    let U := fun y => (u.val (A.param i y)).val
    let W := fderiv ℝ U p.val
    let P := (sphericalNormalFiber Γ (A.param i p.val)).starProjection
    let g := linkChartMetric (A.param i) p.val
    HasDerivAt (deriv (fun t : ℝ => simonCovariantAreaFirstJetDensity A v hk i p.val
      (0,0,0,t • U p.val,t • h,t • P.comp W)))
      ((∑ a, ‖h (coordDir n a)‖^2) +
        ((g⁻¹ * Matrix.gram ℝ (fun b => P (W (EuclideanSpace.single b 1)))).trace -
          ∑ a : Fin d, ∑ b : Fin d, ⟪linkSecondFormFrame A i p a b, U p.val⟫_ℝ ^ 2)) 0 := by
  intro U W P g
  let θ := (A.param i p.val).val
  let X := fderiv ℝ (fun y => (A.param i y).val) p.val
  let e (a : Fin l) := EuclideanSpace.single a (1:ℝ)
  let T := simonEuclideanChartCoords n hk
  let sp := (splitCoords d n).symm
  let F : Fin (n+1) ⊕ Fin l → Vec (d+n) := Sum.elim
    (fun j => sp ((coordDir n j).1 • θ,(coordDir n j).2)) (fun a => sp (X (e a),0))
  let H : Fin (n+1) ⊕ Fin l → Vec (d+n) := Sum.elim
    (fun j => sp (h (coordDir n j),0)) (fun a => sp (W (e a),0))
  have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using hmin.2.1 θ.property
  obtain ⟨hf,hfx,hfg⟩ := simonModelBaseAngularFrame_geometry A hsphere n i p.property
  have hstrain (a j) : ⟪F (.inl a), H j⟫_ℝ + ⟪H (.inl a),F j⟫_ℝ = 0 := by
    have hrad (b) : ⟪θ,h (coordDir n b)⟫_ℝ = 0 := inner_radial_normal _ ⟨_,hh b⟩
    have hrad' (b) : ⟪h (coordDir n b),θ⟫_ℝ = 0 := (real_inner_comm _ _).trans (hrad b)
    cases j with
    | inl b =>
      simp only [F,H,Sum.elim_inl,sp,inner_splitCoords_symm,real_inner_smul_left,
        real_inner_smul_right,hrad,hrad',inner_zero_right,inner_zero_left,mul_zero,add_zero]
    | inr b =>
      have htan : ⟪h (coordDir n a),X (e b)⟫_ℝ = 0 :=
        (real_inner_comm _ _).trans (modelHigh_inner_chartDerivative_normal i p.property ⟨_,hh a⟩ _)
      have hradD : ⟪θ,W (e b)⟫_ℝ = 0 := modelHigh_inner_radial_sectionDerivative i p.property u _
      simp only [F,H,Sum.elim_inl,Sum.elim_inr,sp,inner_splitCoords_symm,real_inner_smul_left,
        hradD,htan,inner_zero_right,mul_zero,add_zero]
  have hblock := hasDerivAt_deriv_modelHeightFrameBlocks F H hf hfx hstrain
    (hfg.symm ▸ (A.posDef_chartMetric p.property).det_pos)
  have ha (t : ℝ) : Matrix.gram ℝ (fun j => F (.inr j)+t • H (.inr j)) =
      Matrix.gram ℝ (fun j => X (e j)+t • W (e j)) := by
    ext a b
    simp only [Matrix.gram_apply,F,H,Sum.elim_inr,← map_smul,← map_add,Prod.smul_mk,
      Prod.mk_add_mk,smul_zero,add_zero,sp,inner_splitCoords_symm,inner_zero_left]
  have hn (j) : ‖H (.inl j)‖^2 = ‖h (coordDir n j)‖^2 := by
    change ‖(splitCoords d n).symm (h (coordDir n j),0)‖^2 = _
    rw [norm_sq_splitCoords_symm]
    simp
  have he := simonCovariantArea_modelHeight_adapted hsphere v hv hk i p u h
  rw [funext he]
  apply hblock.congr_deriv
  have hgF : Matrix.gram ℝ (fun j => F (.inr j)) = g := hfg
  simp only [hn,ha,hgF]
  exact congrArg (_ + ·) (hasDerivAt_deriv_modelAngularNormalArea A hmin u i p).deriv

end

end Schauder.Analyticity
