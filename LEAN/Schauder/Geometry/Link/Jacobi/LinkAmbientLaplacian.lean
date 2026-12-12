import Schauder.Geometry.Link.Charts.LinkCoordinateHessian
import Schauder.Geometry.Link.Jacobi.LinkJacobiProjectionFormula

/-! Componentwise interpretation of the ambient chart Hessian trace. -/

namespace Schauder

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Each coordinate of the ambient chart Hessian trace is the scalar
Laplace–Beltrami operator of that component. -/
theorem LinkAtlas.ambientHessianTrace_apply (A : LinkAtlas l Γ) (u : SmoothNormalSection A)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (j : Fin d) :
    let x := A.param i
    let f (q : Vec l) := (u.val (x q)).val
    A.ambientHessianTrace i f p j =
      A.scalarLaplacian (fun θ => (u.val θ).val j) (x p) := by
  let _ := A.chartedSpace
  intro x f
  let coord : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
  let U (θ : Γ) := (u.val θ).val
  let v := coord ∘ U
  have hv : ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 2 v := by
    exact (coord.contDiff.contMDiff).comp
      ((SmoothNormalSection.contMDiff_ambient A u).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)))
  have hf {q : Vec l} (hq : q ∈ x.source) : ContDiffAt ℝ 2 f q :=
    (u.property i 2).contDiffAt (x.open_source.mem_nhds hq)
  have hD (a : Fin l) {q : Vec l} (hq : q ∈ x.source) :
      chartPartial a (v ∘ x) q = coord (chartPartial a f q) := by
    change chartPartial a (coord ∘ f) q = _
    simp only [chartPartial, coord.fderiv_comp_left ((hf hq).differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply]
  have hD₂ (a b : Fin l) : chartPartial a (chartPartial b (v ∘ x)) p =
      coord (chartPartial a (chartPartial b f) p) := by
    have hEq : chartPartial b (v ∘ x) =ᶠ[𝓝 p] coord ∘ chartPartial b f := by
      filter_upwards [x.open_source.mem_nhds hp] with q hq using hD b hq
    have hd : DifferentiableAt ℝ (chartPartial b f) p :=
      (((hf hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        (by norm_num)
    simp only [chartPartial, hEq.fderiv_eq, coord.fderiv_comp_left hd, ContinuousLinearMap.comp_apply]
  change coord (A.ambientHessianTrace i f p) = A.scalarLaplacian v (x p)
  rw [A.scalarLaplacian_param hv hp]
  have hD₁ (a : Fin l) : chartPartial a (v ∘ A.param i) p =
      coord (chartPartial a f p) := hD a hp
  have hD₂' (a b : Fin l) : chartPartial a (chartPartial b (v ∘ A.param i)) p =
      coord (chartPartial a (chartPartial b f) p) := hD₂ a b
  simp only [ambientHessianTrace, map_sum, map_smul, smul_eq_mul, map_sub, hD₂', hD₁]

end

end Schauder
