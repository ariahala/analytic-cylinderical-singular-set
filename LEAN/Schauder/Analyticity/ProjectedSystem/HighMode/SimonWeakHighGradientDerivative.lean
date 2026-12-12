import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighGradientFrame
import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkCovariantTensor

/-! # The covariant derivative of a smooth normal-valued link one-form -/

namespace Schauder.Analyticity

open Filter Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

open private curryOne_apply covectorAmbientMap_chartPartial_vector from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighGradientFrame

/-- Tensor product of a normal-valued one-form with the restriction of an
ambient coordinate covector, in derivative-slot-first order. -/
private def appendCoordinate {θ : Γ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => linkTangentFiber Γ θ) (sphericalNormalFiber Γ θ))
    (c : Fin d) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => linkTangentFiber Γ θ) (sphericalNormalFiber Γ θ) :=
  let E := ↥(linkTangentFiber Γ θ)
  let N := ↥(sphericalNormalFiber Γ θ)
  let L := continuousMultilinearCurryFin1 ℝ E N
  let π : E →L[ℝ] ℝ := (EuclideanSpace.proj c).comp (linkTangentFiber Γ θ).subtypeL
  let B := (ContinuousLinearMap.smulRightL ℝ E N π).comp (L F)
  (L.symm.toContinuousLinearMap.comp B).uncurryLeft

private theorem appendCoordinate_apply {θ : Γ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => linkTangentFiber Γ θ) (sphericalNormalFiber Γ θ))
    (c : Fin d) (V : Fin 2 → linkTangentFiber Γ θ) :
    appendCoordinate F c V = (V 1).val c • F (fun _ => V 0) := by
  change (V 1).val c • (continuousMultilinearCurryFin1 ℝ (linkTangentFiber Γ θ) (sphericalNormalFiber Γ θ) F (V 0)) = _
  rw [curryOne_apply F (fun _ => V 0)]

/-- The derivative of the component one-forms in the projected ambient frame. -/
def covectorDerivative (T : NormalTensorSection Γ 1)
    (hT : ∀ i (m : ℕ) I, ContDiffOn ℝ m (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source) :
    NormalTensorSection Γ 2 :=
  fun θ => ∑ c, appendCoordinate (covariantNormalTensor A (covectorFrameSection T hT c) 1 θ) c

/-- Chart evaluation of the ambient-coordinate formula. -/
private theorem covectorDerivative_chartValue_sum (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (T : NormalTensorSection Γ 1)
    (hT : ∀ i (m : ℕ) I, ContDiffOn ℝ m (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (I : Fin 2 → Fin l) :
    linkTensorChartValue (A.param i) (covectorDerivative T hT) p I =
      ∑ c : Fin d, (linkChartVector (A.param i) (I 1) p) c •
        linkChartJet (A.param i) (covectorFrameSection T hT c).val 1 p (fun _ => I 0) := by
  let x := A.param i
  let V (j : Fin 2) := (linkTangentFiber Γ (x p)).orthogonalProjectionOnto (linkChartVector x (I j) p)
  let ev := ContinuousMultilinearMap.applyAddHom (R := ℝ) (M₂ := sphericalNormalFiber Γ (x p)) V
  change (ev (∑ c, appendCoordinate (covariantNormalTensor A (covectorFrameSection T hT c) 1 (x p)) c)).val = _
  rw [map_sum,Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (appendCoordinate _ c V).val = _
  rw [appendCoordinate_apply,Submodule.coe_smul]
  have hV : (V 1).val = linkChartVector x (I 1) p :=
    Submodule.starProjection_eq_self_iff.mpr (A.linkChartVector_mem_tangent hp _)
  rw [hV]
  exact congrArg (_ • ·) (linkTensorChartValue_covariantNormalTensor A hs (covectorFrameSection T hT c) i hp 1 (fun _ => I 0))

/-- The globally defined derivative is exactly the normal covariant chart
derivative, including the Christoffel correction for the covector argument. -/
theorem covectorDerivative_chartValue (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (T : NormalTensorSection Γ 1)
    (hT : ∀ i (m : ℕ) I, ContDiffOn ℝ m (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (I : Fin 2 → Fin l) :
    linkTensorChartValue (A.param i) (covectorDerivative T hT) p I =
      linkTensorChartJet (A.param i) T 1 p I := by
  classical
  let x := A.param i
  let P := (sphericalNormalFiber Γ (x p)).starProjection
  let a := I 0
  let b := I 1
  let X (q : Vec l) := linkChartVector x b q
  let f (c : Fin d) (q : Vec l) := ((covectorFrameSection T hT c).val (x q)).val
  let π (c : Fin d) : Vec d →L[ℝ] ℝ := EuclideanSpace.proj c
  let w (c : Fin d) := π c ∘ X
  have hw c : DifferentiableAt ℝ (w c) p := (π c).differentiableAt.comp p
    ((A.contDiffAt_linkChartVector hp 1 b).differentiableAt one_ne_zero)
  have hf c : DifferentiableAt ℝ (f c) p := (((covectorFrameSection T hT c).property i 1).contDiffAt
    (x.open_source.mem_nhds hp)).differentiableAt one_ne_zero
  let J : Fin 1 → Fin l := fun t => I t.succ
  have hval (q : Vec l) : linkTensorChartValue x T q J = ∑ c, w c q • f c q :=
    (covectorAmbientMap_chartVector T i q J).symm.trans (covectorAmbientMap_eq_sum T (x q) (X q))
  have hsplit := chartPartial_sum (f := fun c q => w c q • f c q) (fun c => (hw c).smul (hf c)) a
  have he (c : Fin d) : chartPartial a (w c) p = (chartPartial a X p) c := by
    exact congrArg (fun L : Vec l →L[ℝ] ℝ => L (EuclideanSpace.single a 1))
      ((π c).fderiv_comp_left ((A.contDiffAt_linkChartVector hp 1 b).differentiableAt one_ne_zero))
  have hraw : chartPartial a (fun q => linkTensorChartValue x T q J) p =
      (∑ c, w c p • chartPartial a (f c) p) + covectorAmbientMap T (x p) (chartPartial a X p) := by
    rw [funext hval,hsplit]
    simp only [chartPartial_smul (hf _) (hw _) a,Finset.sum_add_distrib,he]
    rw [covectorAmbientMap_eq_sum]
    rfl
  have hP : P (covectorAmbientMap T (x p) (chartPartial a X p)) =
      covectorAmbientMap T (x p) (chartPartial a X p) :=
    Submodule.starProjection_eq_self_iff.mpr (Subtype.coe_prop _)
  have hcorr : covectorAmbientMap T (x p) (chartPartial a X p) =
      ∑ c, linkChristoffel x p a b c • linkTensorChartValue x T p (fun _ => c) :=
    covectorAmbientMap_chartPartial_vector T hp a b
  rw [covectorDerivative_chartValue_sum hs T hT hp I]
  change (∑ c, w c p • linkChartJet x (covectorFrameSection T hT c).val 1 p (fun _ => a)) =
    P (chartPartial a (fun q => linkTensorChartValue x T q J) p) -
      ∑ t : Fin 1, ∑ c, linkChristoffel x p a (J t) c • linkTensorChartValue x T p (Function.update J t c)
  have hJ c : Function.update J 0 c = fun _ => c := by
    funext t
    fin_cases t
    exact Function.update_self ..
  rw [hraw,map_add,hP,hcorr]
  simp only [Fin.sum_univ_one,hJ,map_sum,map_smul,linkChartJet_one_eq]
  change _ = (_ + _) - _
  exact (add_sub_cancel_right _ _).symm

end
end Schauder.Analyticity
