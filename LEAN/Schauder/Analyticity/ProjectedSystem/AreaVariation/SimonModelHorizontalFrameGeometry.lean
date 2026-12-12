import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelBaseAngularFrame
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHighFrameBlocks
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraph
import Schauder.Geometry.Link.Jacobi.LinkTranslationChartGeometry

/-! # Horizontal velocities of the model cone in the adapted chart basis -/

namespace Schauder.Analyticity

open scoped InnerProductSpace
open private inner_radial_normal from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraph

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

theorem modelHigh_inner_chartDerivative_normal (i : Fin A.count) {x : Vec l}
    (hx : x ∈ (A.param i).source) (h : sphericalNormalFiber Γ (A.param i x)) (z : Vec l) :
    ⟪fderiv ℝ (fun y => (A.param i y).val) x z, h.val⟫_ℝ = 0 := by
  let θ := A.param i x
  have ht : fderiv ℝ (fun y => (A.param i y).val) x z ∈ linkTangentFiber Γ θ := by
    rw [A.linkTangentFiber_eq_range_chartDerivative hx]
    exact ⟨z,rfl⟩
  have ho : sphericalNormalFiber Γ θ ≤ ((ℝ ∙ θ.val) ⊔ linkTangentFiber Γ θ)ᗮ :=
    le_of_eq (sphericalNormalFiber_eq_orthogonal_radial_tangent θ)
  exact (ho h.property) _ (Submodule.mem_sup_right ht)

theorem modelHigh_inner_radial_sectionDerivative (i : Fin A.count) {x : Vec l}
    (hx : x ∈ (A.param i).source) (u : SmoothNormalSection A) (z : Vec l) :
    ⟪(A.param i x).val, fderiv ℝ (fun y => (u.val (A.param i y)).val) x z⟫_ℝ = 0 := by
  let X := fun y => (A.param i y).val
  let U := fun y => (u.val (A.param i y)).val
  have hX := ((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds hx)).differentiableAt (by decide)
  have hU := ((u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds hx)).differentiableAt (by decide)
  have he : (fun y => ⟪X y,U y⟫_ℝ) = fun _ => 0 := funext fun y => inner_radial_normal _ _
  have h := congrArg (fun L : Vec l →L[ℝ] ℝ => L z) ((hX.hasFDerivAt.inner ℝ hU.hasFDerivAt).fderiv)
  change (fderiv ℝ (fun y => ⟪X y,U y⟫_ℝ) x) z = ⟪X x, (fderiv ℝ U x) z⟫_ℝ +
    ⟪(fderiv ℝ X x) z,U x⟫_ℝ at h
  have horth : ⟪(fderiv ℝ X x) z,U x⟫_ℝ = 0 := modelHigh_inner_chartDerivative_normal i hx (u.val _) z
  rw [he, (hasFDerivAt_const (x := x) (0:ℝ)).fderiv,zero_apply,horth,add_zero] at h
  exact h.symm

/-- Independent horizontal base and angular column speeds in the same basis. -/
def simonModelBaseAngularSpeed (h : Point n →L[ℝ] Vec d) (W : Vec l →L[ℝ] Vec d) :
    Fin (n+1) ⊕ Fin l → Vec (d+n) :=
  Sum.elim (fun j => (splitCoords d n).symm (h (coordDir n j),0))
    (fun a => (splitCoords d n).symm (W (EuclideanSpace.single a 1),0))

/-- The relative full-frame Hessian of a pure angular field is the second
derivative of its angular relative Gram area. -/
theorem deriv_deriv_modelAngularColumns_eq (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p : (A.param i).source) (u : SmoothNormalSection A) :
    let X := fderiv ℝ (fun y => (A.param i y).val) p.val
    let W := fderiv ℝ (fun y => (u.val (A.param i y)).val) p.val
    let e (j : Fin l) := EuclideanSpace.single j (1:ℝ)
    let F := simonModelBaseAngularFrame (n := n) A i p.val
    let H := simonModelBaseAngularSpeed (0 : Point n →L[ℝ] Vec d) W
    deriv (deriv (fun t : ℝ => Real.sqrt (Matrix.gram ℝ (fun j => F j+t • H j)).det /
      Real.sqrt (Matrix.gram ℝ F).det)) 0 =
      deriv (deriv (fun t : ℝ => Real.sqrt (Matrix.gram ℝ (fun j => X (e j)+t • W (e j))).det /
        Real.sqrt (linkChartMetric (A.param i) p.val).det)) 0 := by
  intro X W e F H
  let sp := (splitCoords d n).symm
  obtain ⟨hf,hfx,hg⟩ := simonModelBaseAngularFrame_geometry A hs n i p.property
  have hz (j) : H (.inl j) = 0 := by
    simp [H,simonModelBaseAngularSpeed]
  have hstrain (j k) : ⟪F (.inl j),H k⟫_ℝ + ⟪H (.inl j),F k⟫_ℝ = 0 := by
    rw [hz,inner_zero_left,add_zero]
    cases k with
    | inl k => rw [hz,inner_zero_right]
    | inr k =>
      change ⟪sp (_, _),sp (W (e k),0)⟫_ℝ = 0
      rw [inner_splitCoords_symm]
      have hr : ⟪(A.param i p.val).val,W (e k)⟫_ℝ = 0 := modelHigh_inner_radial_sectionDerivative i p.property u _
      simp only [real_inner_smul_left,hr,mul_zero,inner_zero_right,add_zero]
  have hreg : 0 < (Matrix.gram ℝ (fun j => F (.inr j))).det := by
    rw [show Matrix.gram ℝ (fun j => F (.inr j)) = _ from hg]
    exact (A.posDef_chartMetric p.property).det_pos
  have h := (hasDerivAt_deriv_modelHeightFrameBlocks F H hf hfx hstrain hreg).deriv
  have ha (t : ℝ) : Matrix.gram ℝ (fun j => F (.inr j)+t • H (.inr j)) =
      Matrix.gram ℝ (fun j => X (e j)+t • W (e j)) := by
    ext j k
    change ⟪sp (X (e j),0) + t • sp (W (e j),0), sp (X (e k),0) + t • sp (W (e k),0)⟫_ℝ = _
    simp only [← map_smul, ← map_add,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,sp,
      inner_splitCoords_symm,inner_zero_left,Matrix.gram_apply]
  change deriv (deriv _) 0 = (∑ j, ‖H (.inl j)‖^2) +
    deriv (deriv (fun t : ℝ => Real.sqrt (Matrix.gram ℝ (fun j => F (.inr j)+t • H (.inr j))).det /
      Real.sqrt (Matrix.gram ℝ (fun j => F (.inr j))).det)) 0 at h
  simpa only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,zero_add,ha,
    show Matrix.gram ℝ (fun j => F (.inr j)) = _ from hg] using h

end
end Schauder.Analyticity
