import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphLowJetBound
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphChartTransfer
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureSplitting
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.LowJetAffineEstimate

/-! # The chartwise Jacobi remainder on a minimal graph -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal Topology

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private abbrev Low (C : AnnularChartCover A) (j : Fin C.count) (α : ℝ≥0) :=
  HolderChartLowJet α (C.curvatureChartCore j) l d

private abbrev High (C : AnnularChartCover A) (j : Fin C.count) (α : ℝ≥0) :=
  HolderChartHighJet α (C.curvatureChartCore j) l d

private abbrev Field (C : AnnularChartCover A) (j : Fin C.count) (α : ℝ≥0) :=
  HolderSpace α (C.curvatureChartCore j) (Vec d)

private def chartHeight (C : AnnularChartCover A) (j : Fin C.count) :
    linkNormalHolderHeightSpace C α →L[ℝ] CkHolderSpaceOn 2 α (C.heightChartOpens j) (Vec d) :=
  (ContinuousLinearMap.proj j).comp (linkNormalHolderHeightSpace C α).subtypeL

private theorem core_lipschitz (C : AnnularChartCover A) (j : Fin C.count) :
    LipschitzWith 1 (C.coreToHeight j) :=
  (show Isometry (C.coreToHeight j) from fun _ _ => rfl).lipschitzWith

private def chartLow (C : AnnularChartCover A) (hα : α ≤ 1) (j : Fin C.count) :
    linkNormalHolderHeightSpace C α →L[ℝ] Low C j α :=
  (holderChartLowJetL (Ω := C.heightChartOpens j) (convex_ball _ _) hα
    (C.coreToHeight j) (core_lipschitz C j)).comp (chartHeight C j)

private def chartHigh (C : AnnularChartCover A) (j : Fin C.count) :
    linkNormalHolderHeightSpace C α →L[ℝ] High C j α :=
  (holderChartHighJetL (C.coreToHeight j) (core_lipschitz C j)).comp (chartHeight C j)

private def chartOutput (C : AnnularChartCover A) (j : Fin C.count) :
    linkNormalHolderCurvatureSpace C α →L[ℝ] Field C j α :=
  (ContinuousLinearMap.proj j).comp (linkNormalHolderCurvatureSpace C α).subtypeL

attribute [local irreducible] holderChartLowJetL holderChartHighJetL smoothLinkHolderHeight
  linkNormalHolderHeightSpace linkNormalHolderCurvatureSpace

private theorem exists_chart_affine_coefficients
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hα : α ≤ 1) (hα₀ : 0 < α) (j : Fin C.count) :
    ∃ (U : Low C j α → Field C j α) (B : Low C j α → High C j α →L[ℝ] Field C j α),
      AnalyticAt ℝ U 0 ∧ AnalyticAt ℝ B 0 ∧ ∃ ρ > (0 : ℝ),
      ∀ s : linkNormalHolderHeightSpace C α, ‖chartLow C hα j s‖ < ρ → ∀ v : NormalSection Γ,
    (∀ q : C.heightChartOpens j, (v (A.param (C.index j) q)).val = s.val j q) →
    Topology.IsEmbedding (linkDirection v) →
    (∀ p : C.curvatureChartCore j, Function.Injective
      (fderiv ℝ (fun q => (linkNormalGraphChart A v (C.index j) q).val) p)) →
    ∀ p : C.curvatureChartCore j,
      (U (chartLow C hα j s) + B (chartLow C hα j s) (chartHigh C j s)) p =
        (projectedLinkMeanCurvatureInChart A v (C.index j) p).val := by
  let Ω := C.heightChartOpens j
  let K := C.curvatureChartCore j
  have hr : C.radius j < 2 * C.radius j := by linarith only [(C.good j).1]
  have hsub : K ⊆ Ω := closedBall_subset_ball hr
  obtain ⟨U, B, hU, hB, hAff⟩ := exists_analytic_affine_geometricCurvature_on_compact_subchart
    A (C.index j) hsphere (Ω := Ω) (K := K) (convex_ball _ _) (isCompact_closedBall _ _)
    ⟨C.center j, mem_closedBall_self (C.good j).1.le⟩ (convex_closedBall _ _) hsub
    ((closedBall_subset_closedBall hr.le).trans (C.good j).2) hα hα₀
  obtain ⟨ρ, hρ, hAff'⟩ := Metric.eventually_nhds_iff_ball.mp hAff
  refine ⟨U, B, hU, hB, ρ, hρ, ?_⟩
  intro s hs v hv he hi p
  exact hAff' (chartLow C hα j s) (mem_ball_zero_iff.mpr hs) (s.val j) rfl v hv he hi p

private theorem affine_chart_eq_zero_of_minimal
    (C : AnnularChartCover A) (hα : α ≤ 1) (j : Fin C.count)
    {U : Low C j α → Field C j α} {B : Low C j α → High C j α →L[ℝ] Field C j α}
    {ρ : ℝ} (hAff : ∀ s : linkNormalHolderHeightSpace C α, ‖chartLow C hα j s‖ < ρ → ∀ v : NormalSection Γ,
    (∀ q : C.heightChartOpens j, (v (A.param (C.index j) q)).val = s.val j q) →
    Topology.IsEmbedding (linkDirection v) →
    (∀ p : C.curvatureChartCore j, Function.Injective
      (fderiv ℝ (fun q => (linkNormalGraphChart A v (C.index j) q).val) p)) →
    ∀ p : C.curvatureChartCore j,
      (U (chartLow C hα j s) + B (chartLow C hα j s) (chartHigh C j s)) p =
        (projectedLinkMeanCurvatureInChart A v (C.index j) p).val)
    (v : NormalSection Γ) (s : linkNormalHolderHeightSpace C α) (hv : isC2MinimalLinkGraph A v)
    (hrep : ∀ q : C.heightChartOpens j, s.val j q = (v (A.param (C.index j) q)).val)
    (hz : ‖chartLow C hα j s‖ < ρ) :
    U (chartLow C hα j s) + B (chartLow C hα j s) (chartHigh C j s) = 0 := by
  have hsrc : C.curvatureChartCore j ⊆ (A.param (C.index j)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
  apply HolderSpace.ext
  intro p
  have he := hAff s hz v (fun q => (hrep q).symm)
    hv.1 (fun q => ((hv.2.2 (C.index j)).2 q (hsrc q.property)).1) p
  have hzero := projectedLinkMeanCurvatureInChart_eq_zero_of_isC2MinimalLinkGraph A hv (hsrc p.property)
  exact he.trans (congrArg Subtype.val hzero)

attribute [local irreducible] chartLow chartHigh chartHeight

set_option cleanup.letToHave false in
private theorem chart_curvature_germ
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (j : Fin C.count)
    (G : linkNormalHolderHeightSpace C α → Field C j α)
    (hG : ∀ᶠ s : linkNormalHolderHeightSpace C α in 𝓝 0, ∀ v : NormalSection Γ,
      (∀ q : C.heightChartOpens j, (v (A.param (C.index j) q)).val = s.val j q) →
      Topology.IsEmbedding (linkDirection v) →
      (∀ p : C.curvatureChartCore j, Function.Injective
        (fderiv ℝ (fun q => (linkNormalGraphChart A v (C.index j) q).val) p)) →
      ∀ p : C.curvatureChartCore j, G s p = (projectedLinkMeanCurvatureInChart A v (C.index j) p).val)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hGeo : RepresentsProjectedLinkCurvature C ε M) :
    (fun s : linkNormalHolderHeightSpace C α => chartOutput C j (M s)) =ᶠ[𝓝 0] G := by
  have regular := exists_normalGraph_regular_on_chart_cover (α := α) A C hsphere
  let r := regular.choose
  have hr : 0 < r := regular.choose_spec.1
  have hreg := regular.choose_spec.2
  let S := linkNormalHolderHeightSpace C α
  filter_upwards [hG, ball_mem_nhds (0 : S) hε, ball_mem_nhds (0 : S) hr] with s hG' hs hs'
  obtain ⟨v, hv, _⟩ := linkNormalHolderHeightSpace_existsUnique_section C s
  have h := hreg s.val (mem_ball_zero_iff.mp hs') v hv
  apply HolderSpace.ext
  intro p
  exact (hGeo s hs v hv j p).trans (hG' v (hv j) h.1 (fun q => (h.2 j q).2) p).symm

private theorem exists_output_derivative_bound
    {S T Z W Y : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : T →L[ℝ] Y) (low : S →L[ℝ] Z) (high : S →L[ℝ] W)
    {M : S → T} {U : Z → Y} {B : Z → W →L[ℝ] Y}
    (hM : DifferentiableAt ℝ M 0) (hM₀ : M 0 = 0)
    (hU : DifferentiableAt ℝ U 0) (hB : DifferentiableAt ℝ B 0)
    (hNear : (fun s => P (M s)) =ᶠ[𝓝 0] fun s => U (low s) + B (low s) (high s))
    {c : ℝ} (hc : 0 < c) :
    ∃ r > (0 : ℝ), ∀ s : S, ‖low s‖ < r → U (low s) + B (low s) (high s) = 0 →
      ‖P (fderiv ℝ M 0 s)‖ ≤ c * ‖s‖ := by
  have hD : HasFDerivAt (fun s => P (M s)) (P.comp (fderiv ℝ M 0)) 0 :=
    P.hasFDerivAt.comp 0 hM.hasFDerivAt
  have hU₀ : U 0 = 0 := by
    simpa only [hM₀, map_zero, add_zero] using hNear.self_of_nhds.symm
  obtain ⟨r, hr, hlin⟩ := exists_lowJet_radius_linearization_le low high hU hB hD hNear hc
  exact ⟨r, hr, fun s hs hz => hlin s hs (hz.trans hU₀.symm)⟩

set_option cleanup.letToHave false in
/-- The Jacobi derivative evaluated on a Hölder height representing a minimal graph is arbitrarily
small relative to the full height norm on each curvature core, provided the
graph is small in the enlarged-chart `C²` norm. -/
theorem exists_isC2MinimalLinkGraph_represented_chart_jacobi_bound
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (hα₀ : 0 < α)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0) (hM₀ : M 0 = 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M) {c : ℝ} (hc : 0 < c) (j : Fin C.count) :
    ∃ δ > (0 : ℝ), ∀ (v : NormalSection Γ) (V : linkNormalHolderHeightSpace C α) (η : ℝ),
      isC2MinimalLinkGraph A v →
      (∀ (i : Fin C.count) (p : C.heightChartOpens i), V.val i p = (v (A.param (C.index i) p)).val) →
      0 < η → η < δ →
      (∀ (i : Fin C.count) (m : Fin 3), ∀ q ∈ closedBall (C.center i) (2 * C.radius i),
        ‖iteratedFDeriv ℝ (m : ℕ) (fun p => (v (A.param (C.index i) p)).val) q‖ < η) →
      ‖(fderiv ℝ M 0 V).val j‖ ≤ c * ‖V‖ := by
  have coeff := exists_chart_affine_coefficients C hsphere hα hα₀ j
  let U := coeff.choose
  have coeffU := coeff.choose_spec
  let B := coeffU.choose
  have coeffB := coeffU.choose_spec
  have hU : AnalyticAt ℝ U 0 := coeffB.1
  have hB : AnalyticAt ℝ B 0 := coeffB.2.1
  have radius := coeffB.2.2
  let ρ := radius.choose
  have hρ : 0 < ρ := radius.choose_spec.1
  have hAff := radius.choose_spec.2
  let Z := chartLow C hα j
  let H := chartHigh (α := α) C j
  let G (s : linkNormalHolderHeightSpace C α) := U (Z s) + B (Z s) (H s)
  have small := (Z.continuous.tendsto' 0 0 (map_zero Z)).eventually (ball_mem_nhds 0 hρ)
  have hNear := chart_curvature_germ C hsphere j G
    (small.mono fun s hs => hAff s (mem_ball_zero_iff.mp hs)) M hε hGeo
  let P := chartOutput (α := α) C j
  have outputBound := exists_output_derivative_bound
    (S := ↥(linkNormalHolderHeightSpace C α)) (T := ↥(linkNormalHolderCurvatureSpace C α))
    (Z := Low C j α) (W := High C j α) (Y := Field C j α)
    P Z H (M := M) (U := U) (B := B)
  have linearBound := outputBound hM.differentiableAt hM₀ hU.differentiableAt hB.differentiableAt
  have bound := linearBound hNear hc
  let r := bound.choose
  have hr : 0 < r := bound.choose_spec.1
  have hlin := bound.choose_spec.2
  refine ⟨min ρ r / 4, div_pos (lt_min hρ hr) (by norm_num), ?_⟩
  intro v V η hv hrep hη hηδ hjet
  have hZ : ‖chartLow C hα j V‖ ≤ 4 * η := by
    unfold chartLow chartHeight
    exact norm_holderChartLowJetL_represented_le C hα v V j (hrep j) hη.le (hjet j)
  have hZ' : ‖chartLow C hα j V‖ < min ρ r := by linarith only [hZ, hηδ]
  apply hlin V (hZ'.trans_le (min_le_right _ _))
  exact affine_chart_eq_zero_of_minimal C hα j hAff v V hv (hrep j) (hZ'.trans_le (min_le_left _ _))

/-- The Jacobi derivative evaluated on a minimal graph height is arbitrarily
small relative to the full height norm on each curvature core, provided the
graph is small in the enlarged-chart `C²` norm. -/
theorem exists_isC2MinimalLinkGraph_chart_jacobi_bound
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (hα₀ : 0 < α)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0) (hM₀ : M 0 = 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M) {c : ℝ} (hc : 0 < c) (j : Fin C.count) :
    ∃ δ > (0 : ℝ), ∀ (v : SmoothNormalSection A) (η : ℝ),
      isC2MinimalLinkGraph A v.val → 0 < η → η < δ →
      (∀ (i : Fin C.count) (m : Fin 3), ∀ q ∈ closedBall (C.center i) (2 * C.radius i),
        ‖iteratedFDeriv ℝ (m : ℕ) (fun p => (v.val (A.param (C.index i) p)).val) q‖ < η) →
      ‖(fderiv ℝ M 0 (smoothLinkHolderHeight C hα v)).val j‖ ≤
        c * ‖smoothLinkHolderHeight C hα v‖ := by
  have bound := exists_isC2MinimalLinkGraph_represented_chart_jacobi_bound
    C hsphere hα hα₀ M hε hM hM₀ hGeo hc j
  refine ⟨bound.choose, bound.choose_spec.1, ?_⟩
  intro v η hv
  exact bound.choose_spec.2 v.val (smoothLinkHolderHeight C hα v) η hv (smoothLinkHolderHeight_apply C hα v)

/-- The chart Jacobi bound applies in particular to graph links whose radial
cones satisfy the standing minimal-cone assumptions. -/
theorem exists_minimalGraph_chart_jacobi_bound
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (hα₀ : 0 < α)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0) (hM₀ : M 0 = 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M) {c : ℝ} (hc : 0 < c) (j : Fin C.count) :
    ∃ δ > (0 : ℝ), ∀ (v : SmoothNormalSection A) (η : ℝ),
      isMinimalLinkGraph A v → 0 < η → η < δ →
      (∀ (i : Fin C.count) (m : Fin 3), ∀ q ∈ closedBall (C.center i) (2 * C.radius i),
        ‖iteratedFDeriv ℝ (m : ℕ) (fun p => (v.val (A.param (C.index i) p)).val) q‖ < η) →
      ‖(fderiv ℝ M 0 (smoothLinkHolderHeight C hα v)).val j‖ ≤
        c * ‖smoothLinkHolderHeight C hα v‖ := by
  have bound := exists_isC2MinimalLinkGraph_chart_jacobi_bound C hsphere hα hα₀ M hε hM hM₀ hGeo hc j
  exact ⟨bound.choose, bound.choose_spec.1, fun v η hv =>
    bound.choose_spec.2 v η (isC2MinimalLinkGraph_of_isMinimalLinkGraph A v hv)⟩

end

end Schauder.Analyticity
