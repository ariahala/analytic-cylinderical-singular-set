import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationChartBasis
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanJetDensity

/-! # Parity of the independent label-gradient slots of the cone area -/

namespace Schauder.Analyticity

open Matrix
open scoped InnerProductSpace

noncomputable section

private theorem det_gram_even_base {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {d : ℕ} (P H : I → Vec d) (Z : J → Vec d)
    (hPH : ∀ i j, ⟪P i,H j⟫_ℝ = 0) (hPZ : ∀ i a, ⟪P i,Z a⟫_ℝ = 0) (t : ℝ) :
    (gram ℝ (Sum.elim (fun j => P j+(-t) • H j) Z)).det =
      (gram ℝ (Sum.elim (fun j => P j+t • H j) Z)).det := by
  let e : I ⊕ J → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  let R := diagonal e
  let G (t : ℝ) := gram ℝ (Sum.elim (fun j => P j+t • H j) Z)
  have he (i : I ⊕ J) : e i * e i = 1 := by cases i <;> simp [e]
  have hRR : R * R = 1 := by
    rw [show R * R = diagonal (fun i => e i * e i) from diagonal_mul_diagonal e e]
    simp only [he,diagonal_one]
  have hHP (i j) : ⟪H i,P j⟫_ℝ = 0 := (real_inner_comm _ _).trans (hPH j i)
  have hZP (a i) : ⟪Z a,P i⟫_ℝ = 0 := (real_inner_comm _ _).trans (hPZ i a)
  have hpar : G (-t) = R * G t * R := by
    ext i j
    cases i <;> cases j <;> simp [G,R,e,Matrix.gram_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
      inner_add_left,inner_add_right,hPH,hHP,hPZ,hZP,real_inner_smul_left,real_inner_smul_right]
  change (G (-t)).det = (G t).det
  rw [hpar,det_mul,det_mul,mul_right_comm,← det_mul,hRR,det_one,one_mul]

private theorem inner_radius_fderiv_of_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (f : E → Vec d) (hunit : ∀ z, ‖f z‖ = 1) (z u : E) :
    ⟪f z,fderiv ℝ f z u⟫_ℝ = 0 := by
  by_cases hd : DifferentiableAt ℝ f z
  · have h := congrArg (fun L : E →L[ℝ] ℝ => L u) hd.hasFDerivAt.norm_sq.fderiv
    have he : (fun y => ‖f y‖ ^ 2) = fun _ => (1 : ℝ) := by funext y; rw [hunit,one_pow]
    rw [he,(hasFDerivAt_const (x := z) (1 : ℝ)).fderiv,zero_apply,two_nsmul,add_apply,
      ContinuousLinearMap.comp_apply,innerSL_apply_apply] at h
    linarith
  · rw [fderiv_zero_of_not_differentiableAt hd,zero_apply,inner_zero_right]

variable {l d k n : ℕ} {Γ : Set (Vec d)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem labelGradient_gram (A : LinkAtlas l Γ) (v : E → NormalSection Γ) (hk : k=l+1)
    (i : Fin A.count) (x : Vec l) (b : E) (T : Point n →L[ℝ] E) (t : ℝ) :
    let θ := linkDirection (v b) (A.param i x)
    let V := fderiv ℝ (fun a => linkDirection (v a) (A.param i x)) b
    let D := fderiv ℝ (fun y => linkDirection (v b) (A.param i y)) x
    let S := (splitCoords d n).symm
    let P := fun j => S ((coordDir n j).1 • θ,(coordDir n j).2)
    let H := fun j => S (V (T (coordDir n j)),0)
    let Z := fun a : Fin l => S (D (EuclideanSpace.single a 1),0)
    simonSliceEuclideanJetDensity A v hk i x b 0 (t • T) 0 0 0 ^ 2 =
      (gram ℝ (Sum.elim (fun j => P j + t • H j) Z)).det := by
  intro θ V D S P H Z
  let K := simonEuclideanChartCoords n hk
  let r := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  let base := ContinuousLinearMap.fst ℝ (Point n) (Vec l)
  let angular := ContinuousLinearMap.snd ℝ (Point n) (Vec l)
  let axial := ContinuousLinearMap.snd ℝ ℝ (Vec n)
  let L := S.toContinuousLinearMap.comp
    ((((r.smulRight θ + t • (V.comp T)).comp base + D.comp angular).prod (axial.comp base)).comp K.toContinuousLinearMap)
  have hL (u : Vec (k+n)) : L u = S ((K u).1.1 • θ + t • V (T (K u).1) + D (K u).2, (K u).1.2) := rfl
  have hframe : simonSliceEuclideanJetFrame A v hk i x b 0 (t • T) 0 0 0 =
      fun j => L (EuclideanSpace.single j 1) := by
    funext j
    simp only [hL,simonSliceEuclideanJetFrame,simonSliceBaseTangent,simonSliceAngularTangent,
      zero_apply,map_zero,map_smul,smul_apply,zero_add,add_zero,Prod.mk_add_mk,K,S,θ,V,D]
  change Real.sqrt (gram ℝ _).det ^ 2 = _
  rw [hframe]
  change regularChartJacobian L ^ 2 = _
  rw [regularChartJacobian_sq_eq_simonBaseAngularGram hk L]
  congr 2
  funext j
  have hcol (c : Fin (n+1)) : P c + t • H c =
      S ((coordDir n c).1 • θ+t • V (T (coordDir n c)),(coordDir n c).2) := by
    simp only [P,H,← map_smul,← map_add,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]
  cases j <;> simp [hL,K,hcol,Z]

/-- For any constant spherical label the relative Gram density is even in
the complete scaled gradient. The result holds before angular integration. -/
theorem simonSliceEuclideanJetDensity_labelGradient_neg
    (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ) (hk : k=l+1)
    (i : Fin A.count) (x : Vec l) (b : E) (T : Point n →L[ℝ] E) (t : ℝ) :
    simonSliceEuclideanJetDensity A v hk i x b 0 ((-t) • T) 0 0 0 =
      simonSliceEuclideanJetDensity A v hk i x b 0 (t • T) 0 0 0 := by
  let θ := linkDirection (v b) (A.param i x)
  let V := fderiv ℝ (fun a => linkDirection (v a) (A.param i x)) b
  let D := fderiv ℝ (fun y => linkDirection (v b) (A.param i y)) x
  let S := (splitCoords d n).symm
  let P := fun j => S ((coordDir n j).1 • θ,(coordDir n j).2)
  let H := fun j => S (V (T (coordDir n j)),0)
  let Z := fun a : Fin l => S (D (EuclideanSpace.single a 1),0)
  have hunit (a : E) (z : Γ) : ‖linkDirection (v a) z‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using linkDirection_mem_sphere (v a) z (hs z)
  have hp (j m) : ⟪P j,H m⟫_ℝ = 0 := by
    simp only [P,H,S,θ,V,inner_splitCoords_symm,inner_zero_right,add_zero,real_inner_smul_left]
    rw [inner_radius_fderiv_of_unit (fun a => linkDirection (v a) (A.param i x)) (fun a => hunit a _) b]
    exact mul_zero _
  have hz (j a) : ⟪P j,Z a⟫_ℝ = 0 := by
    simp only [P,Z,S,θ,D,inner_splitCoords_symm,inner_zero_right,add_zero,real_inner_smul_left]
    rw [inner_radius_fderiv_of_unit (fun y => linkDirection (v b) (A.param i y)) (fun _ => hunit b _) x]
    exact mul_zero _
  have h := (labelGradient_gram A v hk i x b T (-t)).trans
    ((det_gram_even_base P H Z hp hz t).trans (labelGradient_gram A v hk i x b T t).symm)
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp h

/-- At constant label the full independent gradient covector vanishes. -/
theorem deriv_simonSliceRelativeLabelGradient_zero
    (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ) (hk : k=l+1)
    (i : Fin A.count) (x : Vec l) (b : E) (T : Point n →L[ℝ] E) :
    deriv (fun t : ℝ => simonSliceEuclideanJetDensity A v hk i x b 0 (t • T) 0 0 0 /
      Real.sqrt (linkChartMetric (A.param i) x).det) 0 = 0 := by
  let f (t : ℝ) := simonSliceEuclideanJetDensity A v hk i x b 0 (t • T) 0 0 0 /
    Real.sqrt (linkChartMetric (A.param i) x).det
  have he : (fun t => f (-t)) = f := funext fun t => congrArg (· / Real.sqrt (linkChartMetric (A.param i) x).det)
    (simonSliceEuclideanJetDensity_labelGradient_neg A hs v hk i x b T t)
  have h := deriv_comp_neg f (0 : ℝ)
  rw [he,neg_zero] at h
  change deriv f 0 = 0
  linarith

/-- The mixed degree-one value/gradient derivative of the actual relative
area vanishes pointwise, before the Euler current is integrated. -/
theorem fderiv_simonSliceRelativeLabelGradient_zero
    (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ) (hk : k=l+1)
    (i : Fin A.count) (x : Vec l) (b : E) (T : Point n →L[ℝ] E) :
    fderiv ℝ (fun β => deriv (fun t : ℝ => simonSliceEuclideanJetDensity A v hk i x β 0 (t • T) 0 0 0 /
      Real.sqrt (linkChartMetric (A.param i) x).det) 0) b = 0 := by
  simp only [deriv_simonSliceRelativeLabelGradient_zero A hs v hk i x,fderiv_const_apply]

end
end Schauder.Analyticity
