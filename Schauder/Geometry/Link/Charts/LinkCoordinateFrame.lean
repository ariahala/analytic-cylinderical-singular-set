import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! Tangent coordinate fields for the regular parametrizations of a link. -/

namespace Schauder

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The inverse of any regular parametrization is smooth at its target points. -/
theorem LinkAtlas.contMDiffAt_param_symm (A : LinkAtlas l Γ) {i : Fin A.count} {θ : Γ}
    (hθ : θ ∈ (A.param i).target) :
    letI := A.chartedSpace
    ContMDiffAt (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l)) ∞ (A.param i).symm θ := by
  let _ := A.chartedSpace
  let j := (A.covers θ).choose
  let p := (A.param j).symm θ
  have hp : p ∈ (A.param j).source := (A.param j).map_target (A.covers θ).choose_spec
  have hpoint : (A.param j) p = θ := by
    change (A.param j) ((A.param j).symm θ) = θ
    exact (A.param j).right_inv (A.covers θ).choose_spec
  have hpt : (A.param j) p ∈ (A.param i).target := by
    rw [hpoint]
    exact hθ
  apply contMDiffAt_iff.mpr
  refine ⟨(A.param i).continuousAt_symm hθ, ?_⟩
  change ContDiffWithinAt ℝ ∞ (fun q : Vec l => (A.param i).symm ((A.param j) q)) _ p
  exact (contDiffAt_infty.mpr (A.contDiffAt_transition hp hpt)).contDiffWithinAt

/-- A link chart and its inverse are manifold differentiable on their domains. -/
theorem LinkAtlas.mdifferentiable_param (A : LinkAtlas l Γ) (i : Fin A.count) :
    letI := A.chartedSpace
    (A.param i).MDifferentiable (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l)) := by
  let _ := A.chartedSpace
  exact ⟨fun _ hp => ((A.contMDiffAt_param hp).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
    fun _ hθ => ((A.contMDiffAt_param_symm hθ).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩

/-- A coordinate vector field, obtained by differentiating the parametrization. -/
def LinkAtlas.coordinateField (A : LinkAtlas l Γ) (i : Fin A.count) (a : Fin l) :
    letI := A.chartedSpace
    ∀ θ : Γ, TangentSpace (𝓘(ℝ, Vec l)) θ := by
  let _ := A.chartedSpace
  exact fun θ => mfderiv (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l)) (A.param i) ((A.param i).symm θ)
    (EuclideanSpace.single a 1)

theorem LinkAtlas.coordinateField_param (A : LinkAtlas l Γ) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (a : Fin l) :
    letI := A.chartedSpace
    A.coordinateField i a ((A.param i) p) =
      mfderiv (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l)) (A.param i) p (EuclideanSpace.single a 1) := by
  let _ := A.chartedSpace
  let x := A.param i
  have hpoint : x.symm (x p) = p := x.left_inv hp
  change mfderiv (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l)) x (x.symm (x p))
      (EuclideanSpace.single a 1) =
    mfderiv (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l)) x p (EuclideanSpace.single a 1)
  rw [hpoint]

/-- Coordinate fields are differentiable near their regular chart points. -/
theorem LinkAtlas.contMDiffAt_coordinateField (A : LinkAtlas l Γ) {i : Fin A.count} {θ : Γ}
    (hθ : θ ∈ (A.param i).target) (a : Fin l) :
    letI := A.chartedSpace
    letI := A.isManifold
    ContMDiffAt (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l)).tangent 1 (T% (A.coordinateField i a)) θ := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let I := 𝓘(ℝ, Vec l)
  let x := A.param i
  let e : Vec l := EuclideanSpace.single a 1
  let c (p : Vec l) : TangentBundle I (Vec l) := ⟨p, e⟩
  have hc : ContMDiffAt I I.tangent 1 c (x.symm θ) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have hT : ContMDiffAt I.tangent I.tangent 1 (tangentMap I I x) (c (x.symm θ)) :=
    (A.contMDiffAt_param (x.map_target hθ)).contMDiffAt_tangentMap (by simp)
  have hw := (hT.comp (x.symm θ) hc).comp θ ((A.contMDiffAt_param_symm hθ).of_le (by simp))
  apply hw.congr_of_eventuallyEq
  filter_upwards [x.open_target.mem_nhds hθ] with y hy
  let v : Vec l := A.coordinateField i a y
  have hpoint : x (x.symm y) = y := x.right_inv hy
  change (⟨y, v⟩ : TangentBundle I Γ) = ⟨x (x.symm y), v⟩
  exact congrArg (fun z : Γ => (⟨z, v⟩ : TangentBundle I Γ)) hpoint.symm

/-- Derivatives along coordinate fields agree with ordinary chart partial derivatives. -/
theorem LinkAtlas.mvfderiv_coordinateField_param (A : LinkAtlas l Γ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Γ → F}
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a : Fin l)
    (hu : DifferentiableAt ℝ (u ∘ A.param i) p) :
    letI := A.chartedSpace
    mvfderiv (𝓘(ℝ, Vec l)) u ((A.param i) p) (A.coordinateField i a ((A.param i) p)) =
      chartPartial a (u ∘ A.param i) p := by
  let _ := A.chartedSpace
  let I := 𝓘(ℝ, Vec l)
  let x := A.param i
  have hmem := x.map_source hp
  have hsymm := ((A.contMDiffAt_param_symm hmem).mdifferentiableAt (by simp))
  have hpoint : x.symm (x p) = p := x.left_inv hp
  have hu' : DifferentiableAt ℝ (u ∘ x) (x.symm (x p)) := by
    rw [hpoint]
    exact hu
  have hdiff : MDifferentiableAt I (𝓘(ℝ, F)) u (x p) := by
    have h := hu'.mdifferentiableAt.comp (x p) hsymm
    apply h.congr_of_eventuallyEq
    filter_upwards [x.open_target.mem_nhds hmem] with y hy
    change u y = u (x (x.symm y))
    rw [x.right_inv hy]
  rw [mvfderiv_apply_eq_mfderiv_apply, A.coordinateField_param hp]
  change ((mfderiv I (𝓘(ℝ, F)) u (x p)).comp (mfderiv I I x p))
    (EuclideanSpace.single a 1) = _
  rw [← mfderiv_comp p hdiff ((A.contMDiffAt_param hp).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] <;> rfl

end

end Schauder
