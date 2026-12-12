import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRegTrace
import Schauder.Geometry.Link.Charts.LinkChristoffelTransition
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! # Projected-frame components of a normal-valued one-form -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem curryOne_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) F) (V : Fin 1 → E) :
    continuousMultilinearCurryFin1 ℝ E F W (V 0) = W V := by
  rw [continuousMultilinearCurryFin1_apply]
  apply congrArg W
  funext j
  fin_cases j
  rfl

/-- A one-form evaluated after projecting its ambient input to the tangent fiber. -/
def covectorAmbientMap (T : NormalTensorSection Γ 1) (θ : Γ) : Vec d →L[ℝ] Vec d :=
  (sphericalNormalFiber Γ θ).subtypeL.comp ((continuousMultilinearCurryFin1 ℝ (linkTangentFiber Γ θ) (sphericalNormalFiber Γ θ) (T θ)).comp
    (linkTangentFiber Γ θ).orthogonalProjectionOnto)

/-- The smooth normal section obtained by evaluating a one-form on one projected
ambient coordinate. -/
def covectorFrameSection (T : NormalTensorSection Γ 1)
    (hT : ∀ i (m : ℕ) I, ContDiffOn ℝ m (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source)
    (c : Fin d) : SmoothNormalSection A := by
  refine ⟨fun θ => T θ (fun _ => projectedTangentCoord θ c),?_⟩
  intro i m
  let x := A.param i
  let F (p : Vec l) := ∑ I : Fin 1 → Fin l, (∏ b : Fin 1, projectedChartCoeff x p (I b) c) •
    linkTensorChartValue x T p I
  have hF : ContDiffOn ℝ m F x.source := by
    apply ContDiffOn.sum
    intro I _
    let w (p : Vec l) := ∏ b : Fin 1, projectedChartCoeff x p (I b) c
    have hw : ContDiffOn ℝ m w x.source := by
      intro p hp
      simp only [w,Fin.prod_univ_one]
      exact (A.contDiffAt_linkTangentCoeff hp m (EuclideanSpace.single c 1) (I 0)).contDiffWithinAt
    exact hw.smul (hT i m I)
  exact hF.congr fun p hp => linkTensorValue_projectedFrame A T hp (fun _ => c)

theorem covectorAmbientMap_single (T : NormalTensorSection Γ 1) (θ : Γ) (c : Fin d) :
    covectorAmbientMap T θ (EuclideanSpace.single c 1) = (T θ (fun _ => projectedTangentCoord θ c)).val :=
  congrArg Subtype.val (curryOne_apply (T θ) (fun _ => projectedTangentCoord θ c))

theorem covectorAmbientMap_chartVector (T : NormalTensorSection Γ 1) (i : Fin A.count)
    (p : Vec l) (J : Fin 1 → Fin l) :
    covectorAmbientMap T (A.param i p) (linkChartVector (A.param i) (J 0) p) =
      linkTensorChartValue (A.param i) T p J :=
  congrArg Subtype.val (curryOne_apply (T (A.param i p))
    (fun j => (linkTangentFiber Γ (A.param i p)).orthogonalProjectionOnto (linkChartVector (A.param i) (J j) p)))

theorem covectorAmbientMap_eq_sum (T : NormalTensorSection Γ 1) (θ : Γ) (v : Vec d) :
    covectorAmbientMap T θ v =
      ∑ c, v c • (T θ (fun _ => projectedTangentCoord θ c)).val := by
  simpa only [map_sum,map_smul,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
    covectorAmbientMap_single] using congrArg (covectorAmbientMap T θ) ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm

private theorem covectorAmbientMap_projection (T : NormalTensorSection Γ 1) (θ : Γ) (v : Vec d) :
    covectorAmbientMap T θ ((linkTangentFiber Γ θ).starProjection v) = covectorAmbientMap T θ v := by
  let P := (linkTangentFiber Γ θ).orthogonalProjectionOnto
  have h : P ((linkTangentFiber Γ θ).starProjection v) = P v :=
    (linkTangentFiber Γ θ).orthogonalProjectionOnto_mem_subspace_eq_self (P v)
  change ((continuousMultilinearCurryFin1 ℝ (linkTangentFiber Γ θ) (sphericalNormalFiber Γ θ) (T θ)) (P _)).val = _
  rw [h]
  rfl

open private transition_project_hessian from Schauder.Geometry.Link.Charts.LinkChristoffelTransition

private theorem covectorAmbientMap_chartPartial_vector (T : NormalTensorSection Γ 1)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a b : Fin l) :
    covectorAmbientMap T (A.param i p) (chartPartial a (linkChartVector (A.param i) b) p) =
      ∑ c, linkChristoffel (A.param i) p a b c •
        linkTensorChartValue (A.param i) T p (fun _ => c) := by
  rw [← covectorAmbientMap_projection,transition_project_hessian A hp a b,map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul]
  exact congrArg (_ • ·) (covectorAmbientMap_chartVector T i p (fun _ => c))

end
end Schauder.Analyticity
