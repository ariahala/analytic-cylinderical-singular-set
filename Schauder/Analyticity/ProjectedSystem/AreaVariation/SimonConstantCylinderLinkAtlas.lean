import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMinimalGraphAtlas
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments
import Schauder.Analyticity.Foundations.ModelCone.RegularChartProjectionContinuity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartLinearJacobian

/-! # The angular integration cells of a deformed cylinder -/

namespace Schauder.Analyticity

open Set MeasureTheory

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)}

open private embeddedLinkAtlas embeddedLinkAtlas_integrationCell
  from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments

/-- A regular spherical normal graph carries the original angular coordinates
through the graph map, with one induced chart for each reference chart. -/
def deformedLinkAtlas (A : LinkAtlas l Γ) (v : SmoothNormalSection A)
    (h : isMinimalLinkGraph A v) : LinkAtlas l (range (linkDirection v.val)) :=
  embeddedLinkAtlas A (linkDirection v.val) h.1
    (fun i m x hx => (contDiffAt_graphChart_of_height A v.val h.2.2.choose_spec.1.2.1 hx m
      ((v.property i m).contDiffAt ((A.param i).open_source.mem_nhds hx))).contDiffWithinAt)
    h.2.1

theorem deformedLinkAtlas_source (A : LinkAtlas l Γ) (v : SmoothNormalSection A)
    (h : isMinimalLinkGraph A v) (i : Fin A.count) :
    ((deformedLinkAtlas A v h).param i).source = (A.param i).source := by
  change (A.param i).source ∩ (A.param i) ⁻¹' univ = (A.param i).source
  rw [preimage_univ, inter_univ]

/-- Transport through the graph map preserves the disjoint coordinate cells
including their ordering. -/
theorem deformedLinkAtlas_integrationCell (A : LinkAtlas l Γ) (v : SmoothNormalSection A)
    (h : isMinimalLinkGraph A v) (i : Fin A.count) :
    (deformedLinkAtlas A v h).integrationCell i = A.integrationCell i :=
  embeddedLinkAtlas_integrationCell A (linkDirection v.val) h.1 _ _ i

/-- The chart's Gram density computes the deformed Riemannian volume in the
original angular coordinates. -/
theorem setIntegral_deformedLinkAtlas_chartCell (A : LinkAtlas l Γ) (v : SmoothNormalSection A)
    (h : isMinimalLinkGraph A v) (i : Fin A.count) (f : range (linkDirection v.val) → ℝ) :
    let B := deformedLinkAtlas A v h
    (∫ θ in (B.param i) '' A.integrationCell i, f θ ∂B.riemannianVolume) =
      ∫ x in A.integrationCell i,
        regularChartJacobian (fderiv ℝ (fun y => linkDirection v.val (A.param i y)) x) *
          f (B.param i x) := by
  intro B
  have hsub : A.integrationCell i ⊆ (B.param i).source := by
    rw [show (B.param i).source = (A.param i).source from deformedLinkAtlas_source A v h i]
    exact fun _ hx => hx.1
  rw [B.setIntegral_riemannianVolume_param_image (A.measurableSet_integrationCell i) hsub]
  rfl

open private LinkAtlas.iUnion_image_integrationCell LinkAtlas.measurableSet_image_integrationCell
  LinkAtlas.pairwiseDisjoint_image_integrationCell from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

/-- A signed integral against the induced link volume is the sum of its
ordinary coordinate integrals. -/
theorem integral_link_eq_sum_chartCells (A : LinkAtlas l Γ) {f : Γ → ℝ}
    (hf : Integrable f A.riemannianVolume) :
    (∫ θ, f θ ∂A.riemannianVolume) =
      ∑ i, ∫ x in A.integrationCell i,
        Real.sqrt (linkChartMetric (A.param i) x).det * f (A.param i x) := by
  rw [← setIntegral_univ, ← LinkAtlas.iUnion_image_integrationCell A,
    integral_iUnion_fintype (LinkAtlas.measurableSet_image_integrationCell A)
      (LinkAtlas.pairwiseDisjoint_image_integrationCell A) (fun _ => hf.integrableOn)]
  exact Finset.sum_congr rfl fun i _ => A.setIntegral_riemannianVolume_param_image
    (A.measurableSet_integrationCell i) (fun _ hx => hx.1) f

/-- The projection onto the intrinsic angular tangent plane is continuous in
the point of a smooth embedded link. -/
theorem continuous_linkTangentProjection (A : LinkAtlas l Γ) :
    Continuous (fun θ : Γ => (linkTangentFiber Γ θ).starProjection) := by
  rw [continuous_iff_continuousAt]
  intro θ
  obtain ⟨i, hi⟩ := A.covers θ
  apply ((A.param i).continuousAt_iff_continuousAt_comp_right hi).mpr
  have h := continuousOn_chartFDeriv_starProjection (A.param i) (A.smooth_param i 1)
    (A.regular_param i)
  have hEq : EqOn
      (fun p => (linkTangentFiber Γ (A.param i p)).starProjection)
      (fun p => (fderiv ℝ (fun q => (A.param i q).val) p).range.starProjection)
      (A.param i).source := by
    intro p hp
    exact congrArg (fun S : Submodule ℝ (Vec d) => S.starProjection)
      (A.linkTangentFiber_eq_range_chartDerivative hp)
  exact (h.congr hEq).continuousAt ((A.param i).open_source.mem_nhds ((A.param i).map_target hi))

end

end Schauder.Analyticity
