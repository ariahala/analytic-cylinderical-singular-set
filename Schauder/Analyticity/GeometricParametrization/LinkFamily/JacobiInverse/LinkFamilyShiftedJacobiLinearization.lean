import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyEmbeddedGraphCurvature
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyJacobiLaplacianComparison
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyJacobiPotentialVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphEmbedding
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphRegularity
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyProjectedCurvatureVariation
import Schauder.Geometry.Link.Jets.LinkCompactCoordinateJetDerivativeRecovery

namespace Schauder.Analyticity

open Filter
open scoped BigOperators InnerProductSpace Topology

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)}

private theorem projectedAmbientHessianTrace_add_two_potential_eq_linkJacobiAt
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) :
    let x := A.param i
    let U (q : Vec l) := (u.val (x q)).val
    let P := (sphericalNormalFiber Γ (x p.val)).starProjection
    P (A.ambientHessianTrace i U p.val) + (2 : ℝ) • (∑ a : Fin d, ∑ b : Fin d,
        ⟪linkSecondFormFrame A i p a b, U p.val⟫_ℝ • linkSecondFormFrame A i p a b) =
      linkJacobiAt A u i p := by
  intro x U P
  let N := sphericalNormalFiber Γ (x p.val)
  let Z := A.ambientHessianTrace i U p.val
  let V := ∑ a : Fin d, ∑ b : Fin d,
    ⟪linkSecondFormFrame A i p a b, U p.val⟫_ℝ • linkSecondFormFrame A i p a b
  have hLmem : linkNormalLaplacianAt A u i p ∈ N := by
    rw [A.linkNormalLaplacianAt_trace]
    exact N.sum_mem fun I _ => N.smul_mem _
      (linkChartJet_mem_sphericalNormalFiber x u.val p.val 2 I)
  have hBmem (a b : Fin d) : linkSecondFormFrame A i p a b ∈ N := by
    unfold linkSecondFormFrame
    exact N.sum_mem fun h _ => N.sum_mem fun j _ => N.smul_mem _
      (N.orthogonalProjectionOnto (chartPartial h (linkChartVector x j) p.val)).property
  have hVmem : V ∈ N := N.sum_mem fun a _ => N.sum_mem fun b _ => N.smul_mem _ (hBmem a b)
  have hRmem : P Z + V ∈ N := N.add_mem (N.starProjection_apply_mem Z) hVmem
  have hL : linkNormalLaplacianAt A u i p = P Z + V := by
    let L : N := ⟨linkNormalLaplacianAt A u i p, hLmem⟩
    let R : N := ⟨P Z + V, hRmem⟩
    suffices h : L = R from congrArg Subtype.val h
    apply ext_inner_right ℝ
    intro w
    have hP : ⟪P Z, w.val⟫_ℝ = ⟪Z, w.val⟫_ℝ := by
      change ⟪N.starProjection Z, w.val⟫_ℝ = _
      rw [N.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr w.property]
    have h := A.inner_linkNormalLaplacianAt_eq_ambientHessianTrace_add_potential hsphere u i p w
    change ⟪linkNormalLaplacianAt A u i p, w.val⟫_ℝ = ⟪Z, w.val⟫_ℝ +
      ∑ a : Fin d, ∑ b : Fin d,
        ⟪linkSecondFormFrame A i p a b, U p.val⟫_ℝ * ⟪linkSecondFormFrame A i p a b, w.val⟫_ℝ at h
    change ⟪linkNormalLaplacianAt A u i p, w.val⟫_ℝ = ⟪P Z + V, w.val⟫_ℝ
    simpa only [inner_add_left, hP, V, sum_inner, real_inner_smul_left] using h
  change P Z + (2 : ℝ) • V = linkNormalLaplacianAt A u i p + V
  rw [hL, two_smul, add_assoc]

/-- Pointwise first variation of the fixed-projected two-jet mean curvature
along a smooth normal deformation of the spherical link. -/
theorem hasDerivAt_projectedNormalGraphCurvatureOfJet_eq_shiftedJacobi
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) :
    let P := (sphericalNormalFiber Γ (A.param i p.val)).starProjection
    HasDerivAt (fun t : ℝ => P (sphericalChartMeanCurvatureOfJet
      (sphericalChartTwoJet (linkNormalGraphChart A (t • u.val) i) p.val)))
      (linkJacobiAt A u i p + (l : ℝ) • (u.val (A.param i p.val)).val) 0 := by
  intro P
  let U (q : Vec l) := (u.val (A.param i q)).val
  let H := (linkChartMetric (A.param i) p.val)⁻¹
  let Dg : Matrix (Fin l) (Fin l) ℝ :=
    fun a b => -2 * ⟪U p.val, linkSecondFormCoord A i p a b⟫_ℝ
  let V := ∑ a : Fin d, ∑ b : Fin d,
    ⟪linkSecondFormFrame A i p a b, U p.val⟫_ℝ • linkSecondFormFrame A i p a b
  have h := hasDerivAt_projectedNormalGraphCurvatureOfJet_zero A hsphere u i p
  change HasDerivAt (fun t : ℝ => P (sphericalChartMeanCurvatureOfJet
    (sphericalChartTwoJet (linkNormalGraphChart A (t • u.val) i) p.val)))
    (P (A.ambientHessianTrace i U p.val) + (l : ℝ) • U p.val +
      ∑ a : Fin l, ∑ b : Fin l, (-(H * Dg * H)) a b • linkSecondFormCoord A i p a b) 0 at h
  have hV : (∑ a : Fin l, ∑ b : Fin l, (-(H * Dg * H)) a b • linkSecondFormCoord A i p a b) =
      (2 : ℝ) • V := sum_inverseMetricVariation_smul_secondForm_eq_two_potential A i p (U p.val)
  have hJ : P (A.ambientHessianTrace i U p.val) + (2 : ℝ) • V = linkJacobiAt A u i p :=
    projectedAmbientHessianTrace_add_two_potential_eq_linkJacobiAt A hsphere u i p
  rw [hV, add_right_comm, hJ] at h
  exact h

/-- The pointwise first variation of geometric projected chart curvature
along a smooth normal deformation is the shifted Jacobi operator. -/
theorem hasDerivAt_projectedLinkMeanCurvatureInChart_smul_zero
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) :
    HasDerivAt (fun t : ℝ => (projectedLinkMeanCurvatureInChart A (t • u.val) i p.val).val)
      (linkJacobiAt A u i p + (l : ℝ) • (u.val (A.param i p.val)).val) 0 := by
  apply (hasDerivAt_projectedNormalGraphCurvatureOfJet_eq_shiftedJacobi A hsphere u i p).congr_of_eventuallyEq
  have hAxis : Tendsto (fun t : ℝ => (t, p.val)) (𝓝 0) (𝓝 (0, p.val)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hReg := hAxis.eventually (eventually_contDiffAt_injective_fderiv_linkNormalGraphChart
    A hsphere u i p.property)
  have hEmbed := eventually_isEmbedding_linkDirection_smul_zero A hsphere u
  filter_upwards [hEmbed, hReg] with t ht htReg
  change (sphericalNormalFiber Γ (A.param i p.val)).starProjection
      (sphericalChartMeanCurvature (linkNormalGraphChart A (t • u.val) i) p.val).val =
    (sphericalNormalFiber Γ (A.param i p.val)).starProjection
      (sphericalChartMeanCurvatureOfJet (sphericalChartTwoJet (linkNormalGraphChart A (t • u.val) i) p.val))
  rw [sphericalChartMeanCurvatureOfJet_linkNormalGraphChart_eq A (t • u.val) p.property ht htReg.1 htReg.2]

end

end Schauder.Analyticity
