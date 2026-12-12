import Schauder.Analyticity.Foundations.SharedAnalysis.AnalyticClosedSubmodule
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartCurvatureOverlap
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyHolderChartCoverGeometry
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureChartCover
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkNormalHolderChartSpaces

/-! # The global projected mean-curvature map in normal Hölder spaces -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal Topology

variable {d l : ℕ} {Γ : Set (Vec d)} {α : ℝ≥0}

set_option maxHeartbeats 1300000 in
/-- On a neighborhood of the zero global normal height, the projected
mean-curvature map is analytic from `C^{2,α}` normal heights to `C^{0,α}`
normal fields. Its components are the original-normal projections of the
geometric curvature, and it vanishes at zero if the reference link is minimal. -/
theorem exists_analyticOnNhd_projectedMeanCurvature_on_normalHolderSections
    (A : LinkAtlas l Γ) (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (hα₀ : 0 < α) :
    ∃ (ε : ℝ) (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α),
      0 < ε ∧ AnalyticOnNhd ℝ M (ball 0 ε) ∧
      (∀ V : linkNormalHolderHeightSpace C α, V ∈ ball 0 ε → ∀ v : NormalSection Γ,
        (∀ (j) (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = V.val j q) →
        ∀ (j) (p : C.curvatureChartCore j), (M V).val j p =
          (projectedLinkMeanCurvatureInChart A v (C.index j) p).val) ∧
      (is_minimal_spherical_link A → M 0 = 0) := by
  classical
  let S := linkNormalHolderHeightSpace C α
  let T := linkNormalHolderCurvatureSpace C α
  obtain ⟨δ, F, hδ, hAnal, hF⟩ :=
    exists_analyticOnNhd_geometricCurvature_on_chart_cover A C hsphere hα hα₀
  obtain ⟨r, hr, hGraph⟩ := exists_normalGraph_regular_on_chart_cover (α := α) A C hsphere
  let ε := min δ r
  have hε : 0 < ε := lt_min hδ hr
  have hSmall (V : S) (hV : V ∈ ball 0 ε) : ‖V.val‖ < ε := by
    change dist V.val (0 : LinkHolderChartHeights C α) < ε at hV
    simpa only [dist_zero_right] using hV
  have hBall (V : S) (hV : V ∈ ball 0 ε) : V.val ∈ ball 0 δ :=
    mem_ball_zero_iff.mpr ((hSmall V hV).trans_le (min_le_left _ _))
  have hSource (j : Fin C.count) (p : C.curvatureChartCore j) :
      (p : Vec l) ∈ (A.param (C.index j)).source :=
    (C.good j).2 (closedBall_subset_closedBall
      (le_mul_of_one_le_left (C.good j).1.le (by norm_num)) p.property)
  let Rep (V : S) (v : NormalSection Γ) : Prop :=
    ∀ (j) (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = V.val j q
  have hRegular (V : S) (hV : V ∈ ball 0 ε) (v : NormalSection Γ) (hv : Rep V v) :
      Topology.IsEmbedding (linkDirection v) ∧ ∀ (j) (p : C.curvatureChartCore j),
        let f := fun z => (linkNormalGraphChart A v (C.index j) z).val
        ContDiffAt ℝ 2 f p ∧ Function.Injective (fderiv ℝ f p) :=
    hGraph V.val ((hSmall V hV).trans_le (min_le_right _ _)) v hv
  let F' (V : S) : LinkHolderChartCurvatures C α := F V.val
  have hEval (V : S) (hV : V ∈ ball 0 ε) (v : NormalSection Γ) (hv : Rep V v)
      (j : Fin C.count) (p : C.curvatureChartCore j) : F' V j p =
        (projectedLinkMeanCurvatureInChart A v (C.index j) p).val := by
    have h := hRegular V hV v hv
    exact hF V.val (hBall V hV) v hv h.1 (fun i q => (h.2 i q).2) j p
  have hMem (V : S) (hV : V ∈ ball 0 ε) : F' V ∈ T := by
    obtain ⟨v, hv, _⟩ := linkNormalHolderHeightSpace_existsUnique_section C V
    have h := hRegular V hV v hv
    refine (mem_linkNormalHolderCurvatureSpace C (F' V)).mpr ⟨?_, ?_⟩
    · intro j p
      rw [hEval V hV v hv j p]
      exact (projectedLinkMeanCurvatureInChart A v (C.index j) p).property
    · intro i p j q hpq
      rw [hEval V hV v hv i p, hEval V hV v hv j q]
      exact projectedLinkMeanCurvatureInChart_val_eq_on_overlap A v
        (hSource i p) (hSource j q) hpq h.1 (h.2 i p).1 (h.2 j q).1 (h.2 i p).2 (h.2 j q).2
  let M (V : S) : T := if h : F' V ∈ T then ⟨F' V, h⟩ else 0
  have hM (V : S) (hV : V ∈ ball 0 ε) : (M V).val = F' V := by
    simp only [M, dite_eq_left (hMem V hV)]
  have hMEval (V : S) (hV : V ∈ ball 0 ε) (v : NormalSection Γ) (hv : Rep V v)
      (j : Fin C.count) (p : C.curvatureChartCore j) : (M V).val j p =
        (projectedLinkMeanCurvatureInChart A v (C.index j) p).val := by
    rw [hM V hV, hEval V hV v hv j p]
  refine ⟨ε, M, hε, ?_, hMEval, ?_⟩
  · intro V hV
    let J : S →L[ℝ] LinkHolderChartHeights C α := S.subtypeL
    have hJ : AnalyticAt ℝ J V :=
      @ContinuousLinearMap.analyticAt ℝ _ S _ _ (LinkHolderChartHeights C α) _ _ J V
    have hAnal' : AnalyticAt ℝ F' V := by
      change AnalyticAt ℝ (F ∘ J) V
      have hF_at : AnalyticAt ℝ F (J V) := hAnal V.val (hBall V hV)
      exact hF_at.comp hJ
    have hNear : ∀ᶠ W : S in 𝓝 V, W ∈ ball (0 : S) ε := isOpen_ball.mem_nhds hV
    exact analyticAt_of_eventuallyEq_subtype_val T (isClosed_linkNormalHolderCurvatureSpace C α)
      hAnal' (hNear.mono fun W hW => hM W hW)
  · intro hmin
    have hZero : Rep 0 0 := by
      intro j p
      change (0 : Vec d) = (0 : CkHolderSpaceOn 2 α (C.heightChartOpens j) (Vec d)) p
      simp only [CkHolderSpaceOn.coe_zero, Pi.zero_apply]
    apply Subtype.ext
    funext j
    apply HolderSpace.ext
    intro p
    change (M 0).val j p = (0 : HolderSpace α (C.curvatureChartCore j) (Vec d)) p
    have hz : (projectedLinkMeanCurvatureInChart A 0 (C.index j) p).val = (0 : Vec d) :=
      congrArg Subtype.val (projectedLinkMeanCurvatureInChart_zero A hmin (C.index j) (hSource j p))
    simpa only [HolderSpace.zero_apply] using (hMEval 0 (mem_ball_self hε) 0 hZero j p).trans hz

end Schauder.Analyticity
