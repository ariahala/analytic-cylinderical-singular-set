import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyGlobalHolderCurvature
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2CurvatureLinearization

/-! # Evaluation of the global Hölder curvature derivative -/

namespace Schauder.Analyticity

open Filter Metric TauCeti
open scoped NNReal Topology

variable {d l : ℕ} {Γ : Set (Vec d)} {α : ℝ≥0}

private theorem eventually_smul_mem_ball_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, t • V ∈ ball (0 : E) ε := by
  have hCont : Continuous (fun t : ℝ => t • V) := continuous_id.smul continuous_const
  have hTend : Tendsto (fun t : ℝ => t • V) (𝓝 0) (𝓝 (0 : E)) := by
    simpa only [zero_smul] using hCont.tendsto (0 : ℝ)
  exact hTend.eventually (Metric.ball_mem_nhds 0 hε)

private theorem hasDerivAt_real_smul_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : E) : HasDerivAt (fun t : ℝ => t • V) V 0 := by
  simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const V

private theorem smul_represents_normalHolderHeight
    (A : LinkAtlas l Γ) (C : AnnularChartCover A)
    (V : linkNormalHolderHeightSpace C α) (v : NormalSection Γ)
    (hV : ∀ (j) (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = V.val j q)
    (t : ℝ) (j : Fin C.count) (q : C.heightChartOpens j) :
    ((t • v) (A.param (C.index j) q)).val = (t • V).val j q := by
  change t • (v (A.param (C.index j) q)).val = (t • V.val j) q
  rw [hV j q]
  exact (congrFun (CkHolderSpaceOn.coe_smul t (V.val j)) q).symm

set_option maxHeartbeats 650000 in
/-- Evaluating the Fréchet derivative in a chart gives the derivative along
the corresponding scalar normal deformation. Every compatible Hölder height
is allowed as a direction. -/
theorem hasDerivAt_projectedLinkMeanCurvatureInChart_of_global_fderiv
    (A : LinkAtlas l Γ) (C : AnnularChartCover A)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hAnal : AnalyticAt ℝ M 0)
    (hGeo : ∀ V : linkNormalHolderHeightSpace C α, V ∈ ball 0 ε → ∀ v : NormalSection Γ,
      (∀ (j) (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = V.val j q) →
      ∀ (j) (p : C.curvatureChartCore j), (M V).val j p =
        (projectedLinkMeanCurvatureInChart A v (C.index j) p).val)
    (V : linkNormalHolderHeightSpace C α) (v : NormalSection Γ)
    (hV : ∀ (j) (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = V.val j q)
    (j : Fin C.count) (p : C.curvatureChartCore j) :
    HasDerivAt (fun t : ℝ => (projectedLinkMeanCurvatureInChart A (t • v) (C.index j) p).val)
      ((fderiv ℝ M 0 V).val j p) 0 := by
  let T := linkNormalHolderCurvatureSpace C α
  let select : LinkHolderChartCurvatures C α →L[ℝ] HolderSpace α (C.curvatureChartCore j) (Vec d) :=
    ContinuousLinearMap.proj j
  let eval : T →L[ℝ] Vec d := (HolderSpace.evalCLM p).comp (select.comp T.subtypeL)
  have hEval (U : T) : eval U = U.val j p := by
    change HolderSpace.evalCLM (α := α) p (U.val j) = U.val j p
    exact HolderSpace.evalCLM_apply p (U.val j)
  let line (t : ℝ) : linkNormalHolderHeightSpace C α := t • V
  have hLine : HasDerivAt line V 0 :=
    @hasDerivAt_real_smul_const (linkNormalHolderHeightSpace C α) _
      (Submodule.normedSpace (linkNormalHolderHeightSpace C α)) V
  have hM : HasFDerivAt M (fderiv ℝ M 0) 0 := hAnal.differentiableAt.hasFDerivAt
  have hLineZero : line 0 = 0 := zero_smul ℝ V
  have hMLine : HasFDerivAt M (fderiv ℝ M 0) (line 0) := by
    rw [hLineZero]
    exact hM
  have hVariation : HasDerivAt (M ∘ line) (fderiv ℝ M 0 V) 0 :=
    hMLine.comp_hasDerivAt (0 : ℝ) (f := line) hLine
  have hEvalAt : HasFDerivAt eval eval ((M ∘ line) 0) := eval.hasFDerivAt
  have hChart : HasDerivAt (fun t : ℝ => (M (t • V)).val j p) ((fderiv ℝ M 0 V).val j p) 0 := by
    simpa only [Function.comp_def, line, hEval] using hEvalAt.comp_hasDerivAt (0 : ℝ) hVariation
  apply hChart.congr_of_eventuallyEq
  have hNear := @eventually_smul_mem_ball_zero (linkNormalHolderHeightSpace C α) _
    (Submodule.normedSpace (linkNormalHolderHeightSpace C α)) V ε hε
  filter_upwards [hNear] with t ht
  exact (hGeo (t • V) ht (t • v) (smul_represents_normalHolderHeight A C V v hV t) j p).symm

set_option maxHeartbeats 850000 in
/-- The Fréchet derivative of the global Hölder curvature map at zero is
represented in every chart by the shifted Jacobi two-jet formula, for any
compatible `C^{2,α}` normal height. -/
theorem fderiv_projectedMeanCurvature_on_normalHolderSections_apply
    (A : LinkAtlas l Γ) (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hAnal : AnalyticAt ℝ M 0)
    (hGeo : ∀ V : linkNormalHolderHeightSpace C α, V ∈ ball 0 ε → ∀ v : NormalSection Γ,
      (∀ (j) (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = V.val j q) →
      ∀ (j) (p : C.curvatureChartCore j), (M V).val j p =
        (projectedLinkMeanCurvatureInChart A v (C.index j) p).val)
    (V : linkNormalHolderHeightSpace C α) (v : NormalSection Γ)
    (hV : ∀ (j) (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = V.val j q)
    (j : Fin C.count) (p : C.curvatureChartCore j) :
    let hp : (p : Vec l) ∈ (A.param (C.index j)).source :=
      (C.good j).2 (closedBall_subset_closedBall
        (le_mul_of_one_le_left (C.good j).1.le (by norm_num)) p.property)
    (fderiv ℝ M 0 V).val j p =
      projectedNormalGraphCurvatureLinearizationOfJet A v (C.index j) ⟨p.val, hp⟩ := by
  intro hp
  let p₀ : (A.param (C.index j)).source := ⟨p.val, hp⟩
  have hradius : C.radius j < 2 * C.radius j := by
    rw [two_mul]
    exact lt_add_of_pos_right _ (C.good j).1
  have hpΩ : (p : Vec l) ∈ (C.heightChartOpens j : Set (Vec l)) := by
    change (p : Vec l) ∈ ball (C.center j) (2 * C.radius j)
    exact closedBall_subset_ball hradius p.property
  have hC2 : ContDiffAt ℝ 2 (fun q => (v (A.param (C.index j) q)).val) p.val :=
    ((V.val j).contDiffOn (hV j)).contDiffAt ((C.heightChartOpens j).isOpen.mem_nhds hpΩ)
  have hJet := hasDerivAt_projectedNormalGraphCurvatureOfJet_of_contDiffAt
    A hsphere v (C.index j) p₀ hC2
  apply (hasDerivAt_projectedLinkMeanCurvatureInChart_of_global_fderiv A C M hε hAnal hGeo
    V v hV j p).unique
  apply hJet.congr_of_eventuallyEq
  obtain ⟨r, hr, hRegular⟩ := exists_normalGraph_regular_on_chart_cover (α := α) A C hsphere
  filter_upwards [eventually_smul_mem_ball_zero V.val hr] with t ht
  have h := hRegular (t • V.val) (mem_ball_zero_iff.mp ht) (t • v)
    (smul_represents_normalHolderHeight A C V v hV t)
  let P := (sphericalNormalFiber Γ (A.param (C.index j) p)).starProjection
  let x := linkNormalGraphChart A (t • v) (C.index j)
  change P (sphericalChartMeanCurvature x p).val = P (sphericalChartMeanCurvatureOfJet (sphericalChartTwoJet x p))
  rw [sphericalChartMeanCurvatureOfJet_linkNormalGraphChart_eq A (t • v) hp h.1
    (h.2 j p).1 (h.2 j p).2]

end Schauder.Analyticity
