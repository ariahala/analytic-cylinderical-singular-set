import Schauder.Geometry.Link.Charts.LinkCharts
import TauCeti.Topology.MetricSpace.Holder

/-! # Spatial regularity from coordinate derivatives on a link chart -/

namespace Schauder.Analyticity

open Set
open scoped NNReal

variable {l d : ℕ}

/-- If each first chart derivative of each ambient coordinate is of class
`C^n` on an open set, the differentiable height is of class `C^{n+1}` there. -/
theorem contDiffOn_succ_of_chartPartial_coordinates
    {U : Set (Vec l)} (hU : IsOpen U) {u : Vec l → Vec d}
    (hu : DifferentiableOn ℝ u U) (n : ℕ)
    (h : ∀ (j : Fin d) (k : Fin l), ContDiffOn ℝ n (chartPartial k (fun x => (u x) j)) U) :
    ContDiffOn ℝ (n + 1) u U := by
  apply (contDiffOn_piLp 2).mpr
  intro j
  let z (x : Vec l) := (u x) j
  let L : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
  have hz : DifferentiableOn ℝ z U := L.differentiable.comp_differentiableOn hu
  refine (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr ⟨hz, by simp, ?_⟩
  apply contDiffOn_clm_apply.mpr
  intro w
  have hsum : ContDiffOn ℝ n (fun x => ∑ k : Fin l, w k • chartPartial k z x) U :=
    ContDiffOn.sum (fun k _ => (contDiffOn_const (c := w k)).smul (h j k))
  apply hsum.congr
  intro x _
  have hw : ∑ k : Fin l, w k • EuclideanSpace.single k (1 : ℝ) = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin l) ℝ).sum_repr w
  exact (congrArg (fderiv ℝ z x) hw).symm.trans (by simp [chartPartial])

/-- A fixed linear projection preserves Hölder control of the derivative.
The differentiability assumption is pointwise on the set. -/
theorem exists_holderOnWith_fderiv_linear_comp {S : Set (Vec l)} {f : Vec l → Vec d}
    (L : Vec d →L[ℝ] ℝ) (hf : ∀ p ∈ S, DifferentiableAt ℝ f p) {H β : ℝ≥0}
    (h : HolderOnWith H β (fderiv ℝ f) S) :
    ∃ K, HolderOnWith K β (fderiv ℝ (L ∘ f)) S := by
  let T := ContinuousLinearMap.compL ℝ (Vec l) (Vec d) ℝ L
  refine ⟨‖T‖₊ * H, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  rw [L.fderiv_comp_left (hf x hx), L.fderiv_comp_left (hf y hy)]
  exact (T.lipschitzWith.dist_le_mul _ _).trans (by
    rw [NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.dist_le hx hy) (norm_nonneg T))

/-- Spatial Hölder control of the ambient Hessian passes to each scalar
linear projection on the same set. -/
theorem exists_holderOnWith_hessian_linear_comp {S : Set (Vec l)} {u : Vec l → Vec d}
    (L : Vec d →L[ℝ] ℝ) (hu : ∀ p ∈ S, ContDiffAt ℝ 2 u p) {H β : ℝ≥0}
    (h : HolderOnWith H β (iteratedFDeriv ℝ 2 u) S) :
    ∃ K, HolderOnWith K β (iteratedFDeriv ℝ 2 (L ∘ u)) S := by
  let T := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 2 => Vec l) (Vec d) ℝ L
  refine ⟨‖T‖₊ * H, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  rw [L.iteratedFDeriv_comp_left (hu x hx) le_rfl, L.iteratedFDeriv_comp_left (hu y hy) le_rfl]
  exact (T.lipschitzWith.dist_le_mul _ _).trans (by
    rw [NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.dist_le hx hy) (norm_nonneg T))

end Schauder.Analyticity
