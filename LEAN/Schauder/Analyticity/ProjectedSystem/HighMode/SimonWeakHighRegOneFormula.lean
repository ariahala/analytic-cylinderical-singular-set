import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkCovariantTensor
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighGradientDerivative
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRegOneCoefficient

/-! # The first derivative of the scalar components of a link one-form -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

open private jacobiFrameDirection from Schauder.Geometry.Link.Jacobi.LinkJacobiRoughEnergy
open private covectorAmbientMap_projection from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighGradientFrame
open private appendCoordinate appendCoordinate_apply from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighGradientDerivative

private theorem firstFrameJet_direction (u : SmoothNormalSection A) (i : Fin A.count)
    (p : Vec l) (a : Fin d) :
    linkFrameJet (A.param i) u.val 1 (fun _ => a) p =
      (sphericalNormalFiber Γ (A.param i p)).starProjection
        (fderiv ℝ (fun q => (u.val (A.param i q)).val) p (jacobiFrameDirection A i p a)) := by
  let e : (Fin 1 → Fin l) ≃ Fin l :=
    { toFun := fun I => I 0
      invFun := fun b _ => b
      left_inv := fun I => funext fun t => congrArg I (Fin.eq_zero t).symm
      right_inv := fun _ => rfl }
  simp only [linkFrameJet, Fin.prod_univ_one, linkChartJet_one_eq, chartPartial, jacobiFrameDirection,
    map_sum, map_smul]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem frame_covariantNormalTensor (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) (a : Fin d) :
    (covariantNormalTensor A u 1 (A.param i p) (fun _ => projectedTangentCoord (A.param i p) a)).val =
      linkFrameJet (A.param i) u.val 1 (fun _ => a) p := by
  rw [linkTensorValue_projectedFrame A (covariantNormalTensor A u 1) hp]
  simp only [linkTensorChartValue_covariantNormalTensor A hs u i hp,linkFrameJet]

private theorem covector_firstRow (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (T : NormalTensorSection Γ 1)
    (hT : ∀ i (m : ℕ) I, ContDiffOn ℝ m (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) (a c : Fin d) :
    (∑ I : Fin 2 → Fin l, (∏ j, projectedChartCoeff (A.param i) p (I j) (![a,c] j)) •
      linkTensorChartJet (A.param i) T 1 p I) =
    ∑ b, tangentFrameEntry b c (A.param i p) • linkFrameJet (A.param i)
      (covectorFrameSection T hT b).val 1 (fun _ => a) p := by
  simp_rw [← covectorDerivative_chartValue hs T hT hp]
  rw [← linkTensorValue_projectedFrame A (covectorDerivative T hT) hp]
  let V (j : Fin 2) := projectedTangentCoord (A.param i p) (![a,c] j)
  let ev := ContinuousMultilinearMap.applyAddHom (R := ℝ) (M₂ := sphericalNormalFiber Γ (A.param i p)) V
  change (ev (∑ b, appendCoordinate (covariantNormalTensor A (covectorFrameSection T hT b) 1 _) b)).val = _
  rw [map_sum,Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro b _
  change (appendCoordinate _ b V).val = _
  rw [appendCoordinate_apply,Submodule.coe_smul]
  exact congrArg (_ • ·) (frame_covariantNormalTensor A hs (covectorFrameSection T hT b) i hp a)

theorem firstFrameJet_covectorFrameSection (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (T : NormalTensorSection Γ 1)
    (hT : ∀ i (m : ℕ) I, ContDiffOn ℝ m (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) (a c : Fin d) :
    linkFrameJet (A.param i) (covectorFrameSection T hT c).val 1 (fun _ => a) p =
      (∑ I : Fin 2 → Fin l, (∏ j, projectedChartCoeff (A.param i) p (I j) (![a,c] j)) •
        linkTensorChartJet (A.param i) T 1 p I) +
      ∑ b, tangentFrameEntryDerivative A i a b c p • ((covectorFrameSection T hT b).val (A.param i p)).val := by
  let x := A.param i
  let F (b : Fin d) (q : Vec l) := ((covectorFrameSection T hT b).val (x q)).val
  let G (b : Fin d) (q : Vec l) := tangentFrameEntry b c (x q)
  let P := (sphericalNormalFiber Γ (x p)).starProjection
  let v := jacobiFrameDirection A i p a
  have hF b : DifferentiableAt ℝ (F b) p :=
    (((covectorFrameSection T hT b).property i 1).contDiffAt (x.open_source.mem_nhds hp)).differentiableAt one_ne_zero
  have hG b : DifferentiableAt ℝ (G b) p := (contDiffAt_tangentFrameEntry A i hp 1 b c).differentiableAt one_ne_zero
  have hdecomp : F c = fun q => ∑ b, G b q • F b q := by
    funext q
    exact (covectorAmbientMap_single T (x q) c).symm.trans
      ((covectorAmbientMap_projection T (x q) (EuclideanSpace.single c 1)).symm.trans (covectorAmbientMap_eq_sum T _ _))
  have hfix b : P (F b p) = F b p := Submodule.starProjection_eq_self_iff.mpr (Subtype.coe_prop _)
  rw [covector_firstRow A hs T hT i hp a c]
  simp_rw [firstFrameJet_direction]
  change P (fderiv ℝ (F c) p v) = (∑ b, G b p • P (fderiv ℝ (F b) p v)) +
    ∑ b, fderiv ℝ (G b) p v • F b p
  conv_lhs => rw [hdecomp,fderiv_fun_sum (u := Finset.univ) (A := fun b q => G b q • F b q) (fun b _ => (hG b).smul (hF b))]
  simp only [fderiv_fun_smul (hG _) (hF _),sum_apply,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    map_sum,map_add,map_smul,hfix,Finset.sum_add_distrib]

end
end Schauder.Analyticity
