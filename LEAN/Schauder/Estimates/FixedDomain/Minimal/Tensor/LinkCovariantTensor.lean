import Schauder.MinimalFixedEstimate
import Schauder.Geometry.Link.Jacobi.LinkTranslationChartGeometry
import Schauder.Geometry.Link.Jets.LinkAllOrderFrameJetOverlap
import Schauder.Geometry.Link.Jets.LinkChartJetSmooth
import Schauder.Geometry.Link.Jets.LinkFrameJetReconstruction

/-! The covariant derivatives of a smooth normal section as link tensors. -/

namespace Schauder

open Filter
open scoped BigOperators InnerProductSpace Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem linkChartJet_mem_normal (x : Vec l → Γ) (u : NormalSection Γ)
    (p : Vec l) (j : ℕ) (I : Fin j → Fin l) :
    linkChartJet x u j p I ∈ sphericalNormalFiber Γ (x p) := by
  induction j with
  | zero => exact (u (x p)).property
  | succ j ih =>
    rw [linkChartJet]
    exact Submodule.sub_mem _ (Submodule.coe_mem _) <|
      Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (ih _)

private theorem linkFrameJet_mem_normal (x : Vec l → Γ) (u : NormalSection Γ)
    (p : Vec l) (j : ℕ) (a : Fin j → Fin d) :
    linkFrameJet x u j a p ∈ sphericalNormalFiber Γ (x p) :=
  Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ (linkChartJet_mem_normal x u p j I)

/-- A normal-valued multilinear tensor obtained from its projected ambient
frame components. -/
def linkTensorOfFrame (θ : Γ) {b : ℕ}
    (F : (Fin b → Fin d) → sphericalNormalFiber Γ θ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin b => linkTangentFiber Γ θ)
      (sphericalNormalFiber Γ θ) :=
  ∑ a : Fin b → Fin d,
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin b) (F a)).compContinuousLinearMap
      (fun j => (innerSL ℝ (EuclideanSpace.single (a j) 1 : Vec d)).comp
        (linkTangentFiber Γ θ).subtypeL)

theorem linkTensorOfFrame_apply (θ : Γ) {b : ℕ}
    (F : (Fin b → Fin d) → sphericalNormalFiber Γ θ)
    (v : Fin b → linkTangentFiber Γ θ) :
    ((linkTensorOfFrame θ F v) : Vec d) =
      ∑ a : Fin b → Fin d, (∏ j, ⟪(v j).val, (EuclideanSpace.single (a j) 1 : Vec d)⟫_ℝ) •
        (F a).val := by
  classical
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin b => linkTangentFiber Γ θ)
      (sphericalNormalFiber Γ θ) →+ sphericalNormalFiber Γ θ :=
    ContinuousMultilinearMap.applyAddHom v
  let T (a : Fin b → Fin d) :=
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin b) (F a)).compContinuousLinearMap
      (fun j => (innerSL ℝ (EuclideanSpace.single (a j) 1 : Vec d)).comp
        (linkTangentFiber Γ θ).subtypeL)
  unfold linkTensorOfFrame
  change (ev (∑ a, T a) : Vec d) = _
  rw [map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (T a v : Vec d) = _
  simp only [T,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiRing_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, innerSL_apply_apply,
    Submodule.coe_smul]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => real_inner_comm _ _

/-- The order-`b` covariant derivative, expressed as a tensor on the link. -/
def covariantNormalTensor (A : LinkAtlas l Γ) (u : SmoothNormalSection A)
    (b : ℕ) : NormalTensorSection Γ b := fun θ => by
  let i := (A.covers θ).choose
  let x := A.param i
  let p := x.symm θ
  have hθ : x p = θ := x.right_inv (A.covers θ).choose_spec
  exact linkTensorOfFrame θ fun a => ⟨linkFrameJet x u.val b a p, by
    rw [← hθ]
    exact linkFrameJet_mem_normal x u.val p b a⟩

/-- On chart vectors, the tensor has the stored covariant jet components. -/
theorem linkTensorChartValue_covariantNormalTensor (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source)
    (b : ℕ) (I : Fin b → Fin l) :
    linkTensorChartValue (A.param i) (covariantNormalTensor A u b) p I =
      linkChartJet (A.param i) u.val b p I := by
  let θ := A.param i p
  let v (j : Fin b) : linkTangentFiber Γ θ :=
    ⟨linkChartVector (A.param i) (I j) p, A.linkChartVector_mem_tangent hp (I j)⟩
  have hv : (fun j => (linkTangentFiber Γ θ).orthogonalProjectionOnto
      (linkChartVector (A.param i) (I j) p)) = v :=
    funext fun j => (linkTangentFiber Γ θ).orthogonalProjectionOnto_mem_subspace_eq_self (v j)
  unfold linkTensorChartValue
  rw [hv]
  unfold covariantNormalTensor
  rw [linkTensorOfFrame_apply, A.linkChartJet_eq_sum_linkFrameJet i p hp u.val b I]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  let j := (A.covers θ).choose
  have hj : θ ∈ (A.param j).target := (A.covers θ).choose_spec
  exact A.linkFrameJet_eq_on_overlap hsphere u j i ((A.param j).map_target hj) hp
    ((A.param j).right_inv hj) b a

/-- Further covariant differentiation of the tensor shifts the jet order. -/
theorem linkTensorChartJet_covariantNormalTensor (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) (b j : ℕ) (p : Vec l) (hp : p ∈ (A.param i).source)
    (I : Fin (b + j) → Fin l) :
    linkTensorChartJet (A.param i) (covariantNormalTensor A u b) j p I =
      linkChartJet (A.param i) u.val (b + j) p I := by
  induction j generalizing p with
  | zero => exact linkTensorChartValue_covariantNormalTensor A hsphere u i hp b I
  | succ j ih =>
    let x := A.param i
    let T := covariantNormalTensor A u b
    let J : Fin (b + j) → Fin l := fun a => I a.succ
    have heq : (fun q => linkTensorChartJet x T j q J) =ᶠ[𝓝 p]
        (fun q => linkChartJet x u.val (b + j) q J) := by
      filter_upwards [x.open_source.mem_nhds hp] with q hq
      exact ih q hq J
    have hdiff : chartPartial (I 0) (fun q => linkTensorChartJet x T j q J) p =
        chartPartial (I 0) (fun q => linkChartJet x u.val (b + j) q J) p :=
      congrArg (fun L : Vec l →L[ℝ] Vec d => L (EuclideanSpace.single (I 0) 1)) heq.fderiv_eq
    change linkTensorChartJet x T (j + 1) p I = linkChartJet x u.val ((b + j) + 1) p I
    rw [linkTensorChartJet, linkChartJet]
    dsimp only
    change
      ((sphericalNormalFiber Γ (x p)).orthogonalProjectionOnto
        (chartPartial (I 0) (fun q => linkTensorChartJet x T j q J) p)).val -
        (∑ a : Fin (b + j), ∑ c : Fin l,
          linkChristoffel x p (I 0) (J a) c • linkTensorChartJet x T j p (Function.update J a c)) = _
    rw [hdiff]
    simp only [T, x, ih p hp, J]

end

end Schauder
