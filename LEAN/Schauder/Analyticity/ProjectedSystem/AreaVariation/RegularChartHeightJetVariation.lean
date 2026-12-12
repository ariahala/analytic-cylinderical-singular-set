import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartMovingDirection

/-! # Euler equations for the value and gradient of a transported height -/

namespace Schauder.Analyticity

open Filter Set
open scoped Topology ContDiff

variable {N D m : ℕ}

/-- The area density of an independent height perturbation of a chart, given
the value and gradient of the perturbation at the point. The frame receives
both the derivative of the transport and the transported height derivative. -/
noncomputable def transportedHeightJetArea (f : Vec N → Vec D) (T : Vec N → Vec m →L[ℝ] Vec D)
    (x : Vec N) (a : Vec m) (G : Vec N →L[ℝ] Vec m) : ℝ :=
  regularChartJacobian (fderiv ℝ f x + ((fderiv ℝ T x).flip a + (T x).comp G))

/-- The height jet density is the actual Jacobian of the perturbed parametrization
whenever the supplied height jet is the derivative of a height field. -/
theorem transportedHeightJetArea_eq (f : Vec N → Vec D) (T : Vec N → Vec m →L[ℝ] Vec D)
    (η : Vec N → Vec m) {x : Vec N} (hf : DifferentiableAt ℝ f x) (hT : DifferentiableAt ℝ T x)
    (hη : DifferentiableAt ℝ η x) :
    transportedHeightJetArea f T x (η x) (fderiv ℝ η x) =
      regularChartJacobian (fderiv ℝ (fun z => f z + T z (η z)) x) := by
  change transportedHeightJetArea f T x (η x) (fderiv ℝ η x) =
    regularChartJacobian (fderiv ℝ (f + fun y => T y (η y)) x)
  rw [(hf.hasFDerivAt.add (hT.hasFDerivAt.clm_apply hη.hasFDerivAt)).fderiv]
  simp only [transportedHeightJetArea,add_comm ((fderiv ℝ T x).flip (η x))]

private theorem fderiv_frameJacobian_affine_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Vec N →L[ℝ] Vec D) (A : E →L[ℝ] Vec N →L[ℝ] Vec D) (hL : Function.Injective L) (u : E) :
    fderiv ℝ (fun a => regularChartJacobian (L + A a)) 0 u = fderiv ℝ regularChartJacobian L (A u) := by
  have hJ : HasFDerivAt regularChartJacobian (fderiv ℝ regularChartJacobian L) (L + A 0) := by
    simpa only [map_zero,add_zero] using (analyticAt_regularChartJacobian hL).differentiableAt.hasFDerivAt
  exact congrArg (fun F : E →L[ℝ] ℝ => F u) (hJ.comp 0 (A.hasFDerivAt.const_add L)).fderiv

theorem fderiv_transportedHeightJetArea_value (f : Vec N → Vec D) (T : Vec N → Vec m →L[ℝ] Vec D)
    {x : Vec N} (hi : Function.Injective (fderiv ℝ f x)) (w : Vec m) :
    fderiv ℝ (fun a => transportedHeightJetArea f T x a 0) 0 w =
      fderiv ℝ regularChartJacobian (fderiv ℝ f x) ((fderiv ℝ T x).flip w) := by
  simpa only [transportedHeightJetArea,ContinuousLinearMap.comp_zero,add_zero] using
    fderiv_frameJacobian_affine_apply (fderiv ℝ f x) (fderiv ℝ T x).flip hi w

theorem fderiv_transportedHeightJetArea_gradient (f : Vec N → Vec D) (T : Vec N → Vec m →L[ℝ] Vec D)
    {x : Vec N} (hi : Function.Injective (fderiv ℝ f x)) (H : Vec N →L[ℝ] Vec m) :
    fderiv ℝ (fun G => transportedHeightJetArea f T x 0 G) 0 H =
      fderiv ℝ regularChartJacobian (fderiv ℝ f x) ((T x).comp H) := by
  simpa only [transportedHeightJetArea,map_zero,zero_add,ContinuousLinearMap.compL_apply] using
    fderiv_frameJacobian_affine_apply (fderiv ℝ f x) (ContinuousLinearMap.compL ℝ (Vec N) (Vec m) (Vec D) (T x)) hi H

/-- The divergence of the partial derivatives with respect to the full height
gradient equals the partial derivative with respect to its value, for every
height direction. All spatial derivatives, including angular ones, are retained. -/
theorem transportedHeightJetArea_eulerLagrange (f : Vec N → Vec D) (T : Vec N → Vec m →L[ℝ] Vec D)
    {x : Vec N} (hf : ContDiffAt ℝ 2 f x) (hi : Function.Injective (fderiv ℝ f x))
    (hT : DifferentiableAt ℝ T x)
    (hEL : ∀ w, ∑ i, chartPartial i (fun y => fderiv ℝ regularChartJacobian (fderiv ℝ f y)
      (chartCoordinateVariation i w)) x = 0) (w : Vec m) :
    ∑ i, chartPartial i (fun y => fderiv ℝ (fun G => transportedHeightJetArea f T y 0 G) 0
      (chartCoordinateVariation i w)) x = fderiv ℝ (fun a => transportedHeightJetArea f T x a 0) 0 w := by
  let P := fun y => fderiv ℝ regularChartJacobian (fderiv ℝ f y)
  let W := fun y => T y w
  have hJ : ContDiffAt ℝ 2 regularChartJacobian (fderiv ℝ f x) := (analyticAt_regularChartJacobian hi).contDiffAt
  have hP : DifferentiableAt ℝ P x :=
    ((hJ.fderiv_right (by decide)).comp x (hf.fderiv_right (by decide))).differentiableAt one_ne_zero
  have hW := hT.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hWi : fderiv ℝ W x = (fderiv ℝ T x).flip w := by
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using hW.fderiv
  have hireg : ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℝ f y) :=
    (hf.continuousAt_fderiv (by decide)).preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  have he (i) : (fun y => fderiv ℝ (fun G => transportedHeightJetArea f T y 0 G) 0 (chartCoordinateVariation i w))
      =ᶠ[𝓝 x] fun y => P y (chartCoordinateVariation i (W y)) := by
    filter_upwards [hireg] with y hy
    rw [fderiv_transportedHeightJetArea_gradient f T hy]
    apply congrArg (P y)
    ext a
    simp only [chartCoordinateVariation,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,map_smul,W]
  rw [fderiv_transportedHeightJetArea_value f T hi,← hWi,← sum_chartPartial_movingDirection P W hP hW.differentiableAt hEL]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun L : Vec N →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (he i).fderiv_eq

end Schauder.Analyticity
