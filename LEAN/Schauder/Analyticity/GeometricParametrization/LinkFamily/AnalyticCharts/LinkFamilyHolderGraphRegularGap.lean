import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyGraphPolarNormalTransport
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightSection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartEllipticMatrix
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphEllipticEquation

/-! # Fixed chart geometry for the moving linearization -/

namespace Schauder.Analyticity

open Filter Set Metric TauCeti.PDE ContinuousLinearMap
open scoped NNReal Topology ContDiff

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option maxHeartbeats 850000 in
/-- One bound on the compatible height gives embedding, regular charts, and
projection gaps below one on every curvature core. -/
theorem AnnularChartCover.exists_holderHeight_regular_gap (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ W : linkNormalHolderHeightSpace C α, ‖W‖ < r →
      let v := holderHeightSection C W
      Topology.IsEmbedding (linkDirection v) ∧ ∀ (j : Fin C.count) (p : C.curvatureChartCore j),
        let x := fun q => (linkNormalGraphChart A v (C.index j) q).val
        ContDiffAt ℝ 2 x p ∧ Function.Injective (fderiv ℝ x p) ∧
        ‖(sphericalNormalFiber Γ (A.param (C.index j) p)).starProjection -
          sphericalChartNormalProjection (x p) (fderiv ℝ x p)‖ < 1 := by
  obtain ⟨r₁, hr₁, hreg⟩ := exists_normalGraph_regular_on_chart_cover (α := α) A C hsphere
  obtain ⟨r₂, hr₂, hgap⟩ := C.exists_normalProjectionGap_on_chart_cover (α := α) hsphere
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro W hW v
  have hrep := holderHeightSection_apply C W
  obtain ⟨he, hcharts⟩ := hreg W.val (hW.trans_le (min_le_left _ _)) v hrep
  refine ⟨he, fun j p => ⟨(hcharts j p).1, (hcharts j p).2, ?_⟩⟩
  have hp : (p : Vec l) ∈ (A.param (C.index j)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2 p.property
  have hg := hgap W.val (hW.trans_le (min_le_right _ _)) v hrep (A.param (C.index j) p)
  change ‖(sphericalNormalFiber Γ (A.param (C.index j) p)).starProjection -
      (sphericalNormalFiber (range (linkDirection v))
        (linkNormalGraphChart A v (C.index j) p)).starProjection‖ < 1 at hg
  rw [sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_radialChartDerivative
    A v hp he (hcharts j p).1 (hcharts j p).2] at hg
  exact hg

set_option maxHeartbeats 850000 in
/-- A fixed compatible height ball gives uniform inverse-metric ellipticity
on each closed chart core. -/
theorem AnnularChartCover.exists_holderHeight_uniformlyElliptic_on_cores (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ W : linkNormalHolderHeightSpace C α, ‖W‖ < r →
      ∀ j, ∃ lam Λ, UniformlyEllipticOn (C.curvatureChartCore j : Set (Vec l))
        (fun p => (linkChartMetric (linkNormalGraphChart A (holderHeightSection C W) (C.index j)) p)⁻¹)
        lam Λ := by
  have hsub (j : Fin C.count) : C.curvatureChartCore j ⊆ (A.param (C.index j)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
  choose δ lam Λ hδ hlam hΛ hbounds using fun j =>
    uniform_normalGraph_inverseMetric_bounds_of_differentiableAt A hsphere (C.index j)
      (isCompact_closedBall _ _) (hsub j)
  obtain ⟨r, hr, hsmall⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) hδ
  refine ⟨r, hr, fun W hW j => ?_⟩
  let a (m n : Fin l) (p : Vec l) :=
    (linkChartMetric (linkNormalGraphChart A (holderHeightSection C W) (C.index j)) p)⁻¹ m n
  have h (p : Vec l) (hp : p ∈ C.curvatureChartCore j) :
      (∀ ξ : Vec l, lam j * ‖ξ‖ ^ 2 ≤ ∑ m, ∑ n, ξ m * a m n p * ξ n) ∧
        ∀ m n, |a m n p| ≤ Λ j := by
    let q : C.heightChartOpens j :=
      ⟨p, closedBall_subset_ball (by linarith only [(C.good j).1]) hp⟩
    have hd : DifferentiableAt ℝ (fun x => (holderHeightSection C W (A.param (C.index j) x)).val) p :=
      (((W.val j).contDiffOn (holderHeightSection_apply C W j)).contDiffAt
        ((C.heightChartOpens j).isOpen.mem_nhds q.property)).differentiableAt (by decide)
    have h₀ : ‖(holderHeightSection C W (A.param (C.index j) p)).val‖ ≤ ‖W.val j‖ := by
      change ‖(holderHeightSection C W (A.param (C.index j) q)).val‖ ≤ _
      rw [holderHeightSection_apply C W j q]
      exact (W.val j).norm_apply_le q
    have h₁ : ‖fderiv ℝ (fun x => (holderHeightSection C W (A.param (C.index j) x)).val) p‖ ≤
        ‖W.val j‖ := by
      simpa only [norm_iteratedFDeriv_one] using (W.val j).norm_iteratedFDeriv_apply_le
        (holderHeightSection_apply C W j) (i := 1) (by decide) q
    have hLt : ‖W.val j‖ < δ j :=
      (norm_le_pi_norm W.val j).trans_lt (hW.trans (by simpa using hsmall j))
    exact hbounds j _ p hp hd (h₀.trans_lt hLt) (h₁.trans_lt hLt)
  exact ⟨_, _, uniformlyEllipticOn_chartMatrix (a := a) (hlam j)
    (fun p hp => (h p hp).1) (fun p hp => (h p hp).2)⟩


end Schauder.Analyticity
