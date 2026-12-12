import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanJetDensity

/-! # The area Jacobian of an arbitrary smooth slice triple -/

namespace Schauder.Analyticity

open Set Metric

open private differentiableAt_fixed_right differentiableAt_fixed_left fderiv_prod_apply_eq_add_fixed
  from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalSliceTangentVectors

variable {l d n k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option cleanup.letToHave false

/-- The Euclidean link chart built from an arbitrary height, center, and
link label. This also parametrizes variations of a physical solution. -/
noncomputable def simonTrialChart (A : LinkAtlas l Γ) (v : E → NormalSection Γ)
    (V : Point n → C(Γ,Vec d)) (G : Point n → Vec d × E) (hk : k = l+1) (i : Fin A.count)
    (z : Vec (k+n)) : Vec (d+n) :=
  let u := simonEuclideanChartCoords n hk z
  (splitCoords d n).symm (simonSlicePoint v V G u.1 (A.param i u.2))

/-- The normalized jet-density identity holds for arbitrary differentiable
trials in a smooth chart, even when their images are not stationary. -/
theorem regularChartJacobian_simonTrialChart (v : E → NormalSection Γ)
    (V : Point n → C(Γ,Vec d)) (G : Point n → Vec d × E) (hk : k = l+1) (i : Fin A.count)
    (z : Vec (k+n)) (p : Point n) (x : Vec l) (hz : simonEuclideanChartCoords n hk z = (p,x))
    (hr : 0 < p.1) (hG : DifferentiableAt ℝ G p)
    (hV : DifferentiableAt ℝ (fun y : Point n × Vec l => V y.1 (A.param i y.2)) (p,x))
    (hΘ : DifferentiableAt ℝ (fun y : E × Vec l => linkDirection (v y.1) (A.param i y.2)) ((G p).2,x))
    (hL : DifferentiableAt ℝ (fun y : E × Vec l => linkPolarNormalTransportAt (v y.1) (A.param i y.2)) ((G p).2,x)) :
    regularChartJacobian (fderiv ℝ (simonTrialChart A v V G hk i) z) =
      p.1^l * simonSliceEuclideanJetDensity A v hk i x (G p).2 (fderiv ℝ (fun y => (G y).1) p)
        (p.1 • fderiv ℝ (fun y => (G y).2) p) (p.1⁻¹ • V p (A.param i x))
        (fderiv ℝ (fun y => V y (A.param i x)) p) (p.1⁻¹ • fderiv ℝ (fun y => V p (A.param i y)) x) := by
  let T := simonEuclideanChartCoords n hk
  let e := (splitCoords d n).symm
  let F (u : Point n × Vec l) := simonSlicePoint v V G u.1 (A.param i u.2)
  let L := fderiv ℝ (simonTrialChart A v V G hk i) z
  let N := L.comp (simonEuclideanAngularDilation n hk p.1⁻¹)
  have hT : T z = (p,x) := hz
  have hGj : DifferentiableAt ℝ (fun w : Point n × Vec l => G w.1) (p,x) :=
    hG.comp (p,x) (f := Prod.fst) differentiableAt_fst
  have hpar : DifferentiableAt ℝ (fun w : Point n × Vec l => ((G w.1).2,w.2)) (p,x) :=
    hGj.snd.prodMk differentiableAt_snd
  have hrj : DifferentiableAt ℝ (fun w : Point n × Vec l => w.1.1) (p,x) :=
    (ContinuousLinearMap.fst ℝ ℝ (Vec n)).differentiableAt.comp (p,x) (f := Prod.fst) differentiableAt_fst
  have hyj : DifferentiableAt ℝ (fun w : Point n × Vec l => w.1.2) (p,x) :=
    (ContinuousLinearMap.snd ℝ ℝ (Vec n)).differentiableAt.comp (p,x) (f := Prod.fst) differentiableAt_fst
  have hF : DifferentiableAt ℝ F (p,x) :=
    ((hGj.fst.add (hrj.smul (hΘ.comp (p,x) (f := fun w : Point n × Vec l => ((G w.1).2,w.2)) hpar))).add ((hL.comp (p,x) (f := fun w : Point n × Vec l => ((G w.1).2,w.2)) hpar).clm_apply hV)).prodMk hyj
  have hVb : DifferentiableAt ℝ (fun y => V y (A.param i x)) p :=
    differentiableAt_fixed_right (F := fun y : Point n × Vec l => V y.1 (A.param i y.2)) hV
  have hΘb : DifferentiableAt ℝ (fun b => linkDirection (v b) (A.param i x)) (G p).2 :=
    differentiableAt_fixed_right (F := fun y : E × Vec l => linkDirection (v y.1) (A.param i y.2)) hΘ
  have hLb : DifferentiableAt ℝ (fun b => linkPolarNormalTransportAt (v b) (A.param i x)) (G p).2 :=
    differentiableAt_fixed_right (F := fun y : E × Vec l => linkPolarNormalTransportAt (v y.1) (A.param i y.2)) hL
  have hVx : DifferentiableAt ℝ (fun y => V p (A.param i y)) x :=
    differentiableAt_fixed_left (F := fun y : Point n × Vec l => V y.1 (A.param i y.2)) hV
  have hΘx : DifferentiableAt ℝ (fun y => linkDirection (v (G p).2) (A.param i y)) x :=
    differentiableAt_fixed_left (F := fun y : E × Vec l => linkDirection (v y.1) (A.param i y.2)) hΘ
  have hLx : DifferentiableAt ℝ (fun y => linkPolarNormalTransportAt (v (G p).2) (A.param i y)) x :=
    differentiableAt_fixed_left (F := fun y : E × Vec l => linkPolarNormalTransportAt (v y.1) (A.param i y.2)) hL
  have hframe (j : Fin (k+n)) : N (EuclideanSpace.single j 1) =
      simonSliceEuclideanJetFrame A v hk i x (G p).2 (fderiv ℝ (fun y => (G y).1) p)
        (p.1 • fderiv ℝ (fun y => (G y).2) p) (p.1⁻¹ • V p (A.param i x))
        (fderiv ℝ (fun y => V y (A.param i x)) p) (p.1⁻¹ • fderiv ℝ (fun y => V p (A.param i y)) x) j := by
    let w := EuclideanSpace.single j (1:ℝ)
    let u := (T w).1
    let ξ := (T w).2
    change (fderiv ℝ ((e ∘ F) ∘ T) z) (simonEuclideanAngularDilation n hk p.1⁻¹ w) = _
    rw [T.comp_right_fderiv,e.comp_fderiv]
    change e (fderiv ℝ F (T z) (T (simonEuclideanAngularDilation n hk p.1⁻¹ w))) = _
    rw [hT,simonEuclideanChartCoords_angularDilation_apply,fderiv_prod_apply_eq_add_fixed hF]
    change e (fderiv ℝ (fun y => simonSlicePoint v V G y (A.param i x)) p u +
      fderiv ℝ (fun y => simonSlicePoint v V G p (A.param i y)) x (p.1⁻¹ • ξ)) = _
    rw [map_smul, fderiv_simonSlicePoint_base_apply v V G hr.ne' (A.param i x) hG hVb hΘb hLb u,
      inv_smul_fderiv_simonSlicePoint_angular_apply A v V G i hr.ne' hVx hΘx hLx ξ]
    rfl
  have hcomp : N.comp (simonEuclideanAngularDilation n hk p.1) = L := by
    ext w : 1
    change L (simonEuclideanAngularDilation n hk p.1⁻¹ (simonEuclideanAngularDilation n hk p.1 w)) = L w
    congr 1
    apply T.injective
    rw [simonEuclideanChartCoords_angularDilation_apply,simonEuclideanChartCoords_angularDilation_apply,
      smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hfac : regularChartJacobian L = p.1^l * regularChartJacobian N := by
    rw [← hcomp, regularChartJacobian_eq_normDet, regularChartJacobian_eq_normDet]
    change (N.toLinearMap ∘ₗ (simonEuclideanAngularDilation n hk p.1).toLinearMap).normDet = _
    rw [LinearMap.normDet_comp_of_finrank_eq _ _ rfl, LinearMap.normDet_eq_norm_det,
      det_simonEuclideanAngularDilation, norm_pow, Real.norm_of_nonneg hr.le, mul_comm]
  refine hfac.trans (congrArg (p.1^l * ·) ?_)
  unfold regularChartJacobian simonSliceEuclideanJetDensity
  rw [show (fun j => N (EuclideanSpace.single j 1)) = _ from funext hframe]

end Schauder.Analyticity
