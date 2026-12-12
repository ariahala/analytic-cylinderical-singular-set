import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureSplitting
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightSection

/-! # The geometric curvature variation at a nonzero normal height -/

namespace Schauder.Analyticity

open Filter Metric TauCeti
open scoped NNReal Topology

private theorem hasDerivAt_add_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W V : E) : HasDerivAt (fun t : ℝ => W + t • V) V 0 := by
  have h := (hasDerivAt_const (0 : ℝ) W).add ((hasDerivAt_id (0 : ℝ)).smul_const V)
  change HasDerivAt (fun t : ℝ => W + t • V) (0 + 1 • V) 0 at h
  simpa only [zero_add, one_smul] using h

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option maxHeartbeats 1500000 in
set_option maxHeartbeats 1300000 in
private theorem holderHeightSection_add_smul
    (C : AnnularChartCover A) (W V : linkNormalHolderHeightSpace C α) (t : ℝ) :
    holderHeightSection C (W + t • V) = holderHeightSection C W + t • holderHeightSection C V := by
  refine holderHeightSection_eq_of_represents C _ _ fun j q => ?_
  have hsum : (W + t • V).val j q = W.val j q + t • V.val j q := by
    change (W.val j + t • V.val j) q = _
    simp only [CkHolderSpaceOn.coe_add, Pi.add_apply, CkHolderSpaceOn.coe_smul, Pi.smul_apply]
  rw [hsum]
  change (holderHeightSection C W (A.param (C.index j) q)).val +
      t • (holderHeightSection C V (A.param (C.index j) q)).val = _
  rw [holderHeightSection_apply, holderHeightSection_apply]

set_option maxHeartbeats 1300000 in
/-- On each chart core, the global derivative at a small compatible height is
the derivative of the geometric projected curvature along the physical affine
normal deformation. Both the base height and the direction are Hölder heights. -/
theorem hasDerivAt_projectedLinkMeanCurvatureInChart_of_global_fderiv_at
    (C : AnnularChartCover A)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hGeo : RepresentsProjectedLinkCurvature C ε M)
    (W V : linkNormalHolderHeightSpace C α) (hW : W ∈ ball 0 ε) (hM : DifferentiableAt ℝ M W)
    (j : Fin C.count) (p : C.curvatureChartCore j) :
    HasDerivAt (fun t : ℝ => (projectedLinkMeanCurvatureInChart A
      (holderHeightSection C W + t • holderHeightSection C V) (C.index j) p).val)
      ((fderiv ℝ M W V).val j p) 0 := by
  let θ := A.param (C.index j) p
  let eval := holderCurvatureEvalL C α θ
  let line (t : ℝ) : linkNormalHolderHeightSpace C α := W + t • V
  have hline : HasDerivAt line V 0 :=
    @hasDerivAt_add_smul_const (linkNormalHolderHeightSpace C α) _
      (Submodule.normedSpace (linkNormalHolderHeightSpace C α)) W V
  have hline₀ : line 0 = W := by simp only [line, zero_smul, add_zero]
  have hMline : HasFDerivAt M (fderiv ℝ M W) (line 0) := hline₀.symm ▸ hM.hasFDerivAt
  have hcurve : HasDerivAt (M ∘ line) (fderiv ℝ M W V) 0 :=
    hMline.comp_hasDerivAt (0 : ℝ) (f := line) hline
  have hchart : HasDerivAt (fun t : ℝ => eval (M (line t))) (eval (fderiv ℝ M W V)) 0 :=
    eval.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve
  have hderiv : eval (fderiv ℝ M W V) = (fderiv ℝ M W V).val j p :=
    holderCurvatureEvalL_chart C (fderiv ℝ M W V) j p
  rw [hderiv] at hchart
  apply hchart.congr_of_eventuallyEq
  have htend : Tendsto line (𝓝 0) (𝓝 W) := by
    rw [← hline₀]
    exact @HasDerivAt.continuousAt ℝ _ ↥(linkNormalHolderHeightSpace C α)
      (Submodule.normedAddCommGroup (linkNormalHolderHeightSpace C α))
      (Submodule.normedSpace (linkNormalHolderHeightSpace C α)) line V 0 hline
  filter_upwards [htend.eventually (isOpen_ball.mem_nhds hW)] with t ht
  change _ = holderCurvatureEvalL C α (A.param (C.index j) p) (M (line t))
  rw [holderCurvatureEvalL_chart]
  have hgeom := hGeo (line t) ht (holderHeightSection C (line t))
    (holderHeightSection_apply C (line t)) j p
  rw [show holderHeightSection C (line t) =
    holderHeightSection C W + t • holderHeightSection C V from holderHeightSection_add_smul C W V t] at hgeom
  exact hgeom.symm

end Schauder.Analyticity
