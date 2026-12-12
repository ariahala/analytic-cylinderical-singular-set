import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphCompactRegularity
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphUniformEmbedding
import TauCeti.Analysis.Holder.OpenSet

/-! # Small normal graphs in the Hölder norm of a finite chart cover -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal Topology

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)} {α : ℝ≥0}

private def graphCoverOpen {A : LinkAtlas l Γ} (C : AnnularChartCover A)
    (j : Fin C.count) : TopologicalSpace.Opens (Vec l) :=
  ⟨ball (C.center j) (2 * C.radius j), isOpen_ball⟩

private def graphCoverChart {A : LinkAtlas l Γ} (C : AnnularChartCover A)
    (j : Fin C.count) : OpenPartialHomeomorph (Vec l) Γ :=
  (A.param (C.index j)).restr (graphCoverOpen C j)

private theorem graphCoverChart_source {A : LinkAtlas l Γ} (C : AnnularChartCover A)
    (j : Fin C.count) : (graphCoverChart C j).source = graphCoverOpen C j := by
  rw [graphCoverChart, OpenPartialHomeomorph.restr_source' _ _ (graphCoverOpen C j).isOpen]
  exact inter_eq_right.mpr (ball_subset_closedBall.trans (C.good j).2)

private theorem graphCover_radius_lt {A : LinkAtlas l Γ} (C : AnnularChartCover A)
    (j : Fin C.count) : C.radius j < 2 * C.radius j := by
  rw [two_mul]
  exact lt_add_of_pos_right _ (C.good j).1

/-- Restricting the original charts to their enlarged balls gives an atlas
whose entire sources are controlled by the product of chart height norms. -/
private def graphCoverAtlas {A : LinkAtlas l Γ} (C : AnnularChartCover A) : LinkAtlas l Γ where
  count := C.count
  param := graphCoverChart C
  compact_link := A.compact_link
  covers θ := by
    obtain ⟨j, q, hq, rfl⟩ := C.covers θ
    have hs : q ∈ (graphCoverChart C j).source := by
      rw [graphCoverChart_source]
      exact ball_subset_ball (graphCover_radius_lt C j).le hq
    exact ⟨j, (graphCoverChart C j).map_source hs⟩
  smooth_param j n := by
    rw [graphCoverChart_source]
    exact (A.smooth_param (C.index j) n).mono (ball_subset_closedBall.trans (C.good j).2)
  regular_param j q hq := by
    rw [graphCoverChart_source] at hq
    exact A.regular_param (C.index j) q ((C.good j).2 (ball_subset_closedBall hq))

private theorem contDiffAt_linkNormalGraphChart_of_contDiffOn_height (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : NormalSection Γ) (i : Fin A.count) {q : Vec l}
    (hq : q ∈ (A.param i).source)
    (hv : ContDiffOn ℝ 2 (fun z => (v (A.param i z)).val) (A.param i).source) :
    ContDiffAt ℝ 2 (fun z => (linkNormalGraphChart A v i z).val) q := by
  let x := A.param i
  let Y (z : Vec l) := (x z).val + (v (x z)).val
  have hnear := x.open_source.mem_nhds hq
  have hY : ContDiffAt ℝ 2 Y q := ((A.smooth_param i 2).contDiffAt hnear).add (hv.contDiffAt hnear)
  have hne : Y q ≠ 0 := by
    intro hz
    have h := linkDirection_mem_sphere v (x q) (hsphere (x q))
    rw [Metric.mem_sphere, dist_zero_right] at h
    change ‖(‖Y q‖⁻¹ : ℝ) • Y q‖ = 1 at h
    simp [hz] at h
  exact (((hY.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne))).smul hY

set_option maxHeartbeats 1500000 in
/-- One bound on the product norm of the enlarged chart heights ensures
global embedding and regular `C²` graphs on every closed chart core. -/
theorem exists_normalGraph_regular_on_chart_cover (A : LinkAtlas l Γ) (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    let Ω (j : Fin C.count) : TopologicalSpace.Opens (Vec l) :=
      ⟨ball (C.center j) (2 * C.radius j), isOpen_ball⟩
    let K (j : Fin C.count) := closedBall (C.center j) (C.radius j)
    ∃ ε > (0 : ℝ), ∀ (V : ∀ j, CkHolderSpaceOn 2 α (Ω j) (Vec d)), ‖V‖ < ε →
      ∀ v : NormalSection Γ, (∀ (j) (q : Ω j), (v (A.param (C.index j) q)).val = V j q) →
      Topology.IsEmbedding (linkDirection v) ∧ ∀ (j) (q : K j),
        let f := fun z => (linkNormalGraphChart A v (C.index j) z).val
        ContDiffAt ℝ 2 f q ∧ Function.Injective (fderiv ℝ f q) := by
  intro Ω K
  let B := graphCoverAtlas C
  let W := ∀ j, CkHolderSpaceOn 2 α (Ω j) (Vec d)
  let Rep (V : W) (v : NormalSection Γ) : Prop :=
    ∀ (j) (q : Ω j), (v (A.param (C.index j) q)).val = V j q
  let I := {a : W × NormalSection Γ // Rep a.1 a.2}
  let height (a : I) := a.val.1
  let v (a : I) := a.val.2
  let p := Filter.comap height (𝓝 0)
  let g (a : I) (j : Fin C.count) (q : Vec l) := (v a (B.param j q)).val
  have hSource (j : Fin C.count) : (B.param j).source = Ω j := graphCoverChart_source C j
  have hCore (j : Fin C.count) : K j ⊆ (B.param j).source := by
    rw [hSource]
    exact closedBall_subset_ball (graphCover_radius_lt C j)
  have hRep (a : I) (j : Fin C.count) (q : Ω j) : g a j q = height a j q := a.property j q
  have hC2 (a : I) (j : Fin C.count) : ContDiffOn ℝ 2 (g a j) (B.param j).source := by
    rw [hSource]
    exact (height a j).contDiffOn (hRep a j)
  have hC1 (a : I) (j : Fin C.count) : ContDiffOn ℝ 1 (g a j) (B.param j).source :=
    (hC2 a j).of_le (by norm_num)
  have hBounds (a : I) (j : Fin C.count) {q : Vec l} (hq : q ∈ (B.param j).source) :
      ‖g a j q‖ ≤ ‖height a‖ ∧ ‖fderiv ℝ (g a j) q‖ ≤ ‖height a‖ := by
    have hqOpen : q ∈ (Ω j : Set (Vec l)) := by
      rw [← hSource j]
      exact hq
    let x : Ω j := ⟨q, hqOpen⟩
    have hj : ‖height a j‖ ≤ ‖height a‖ := norm_le_pi_norm (height a) j
    constructor
    · change ‖g a j x‖ ≤ ‖height a‖
      rw [hRep a j x]
      exact ((height a j).norm_apply_le x).trans hj
    · have hD : ‖fderiv ℝ (g a j) q‖ ≤ ‖height a j‖ := by
        simpa only [norm_iteratedFDeriv_one] using
          (height a j).norm_iteratedFDeriv_apply_le (hRep a j) (i := 1) (by decide) x
      exact hD.trans hj
  have hNear (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ a in p, ‖height a‖ < δ := by
    have hw : Tendsto height p (𝓝 0) := tendsto_comap
    have hn : Tendsto (fun a => ‖height a‖) p (𝓝 0) := by simpa only [norm_zero] using hw.norm
    exact hn.eventually_lt_const hδ
  have hSmall (j : Fin C.count) {S : Set (Vec l)} (hS : S ⊆ (B.param j).source)
      (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ a in p, ∀ q ∈ S, ‖g a j q‖ < δ ∧ ‖fderiv ℝ (g a j) q‖ < δ :=
    (hNear δ hδ).mono fun a ha q hq =>
      ⟨(hBounds a j (hS hq)).1.trans_lt ha, (hBounds a j (hS hq)).2.trans_lt ha⟩
  have hHeight (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ a in p, ∀ θ : Γ, ‖(v a θ).val‖ < δ := by
    filter_upwards [hNear δ hδ] with a ha
    intro θ
    obtain ⟨j, q, hq, rfl⟩ := C.covers θ
    exact (hBounds a j (hCore j (ball_subset_closedBall hq))).1.trans_lt ha
  have hEmbed : ∀ᶠ a in p, Topology.IsEmbedding (linkDirection (v a)) :=
    eventually_isEmbedding_linkDirection_of_uniform_c1_convergence B hsphere (p := p) (v := v)
      (Eventually.of_forall hC1) hHeight (fun j {_} _ hS δ hδ =>
        (hSmall j hS δ hδ).mono fun a ha q hq => (ha q hq).2)
  let Good (w : NormalSection Γ) : Prop := Topology.IsEmbedding (linkDirection w) ∧
    ∀ (j) (q : K j),
      let f := fun z => (linkNormalGraphChart A w (C.index j) z).val
      ContDiffAt ℝ 2 f q ∧ Function.Injective (fderiv ℝ f q)
  have hCoreReg : ∀ᶠ a in p, ∀ (j) (q : K j),
      Function.Injective (fderiv ℝ (fun z => (linkNormalGraphChart B (v a) j z).val) q) :=
    Filter.eventually_all.mpr fun j =>
      (eventually_contDiffAt_injective_fderiv_linkNormalGraphChart_of_uniform_c1_convergence
        B hsphere j (p := p) (v := v) (K := K j) (isCompact_closedBall _ _) (hCore j)
        (Eventually.of_forall fun a => hC1 a j)
        (fun {_} _ hS δ hδ => hSmall j hS δ hδ)).mono fun a ha q => (ha q q.property).2
  have hGood : ∀ᶠ a in p, Good (v a) := (hEmbed.and hCoreReg).mono fun a ha => by
    refine ⟨ha.1, fun j q => ⟨?_, ha.2 j q⟩⟩
    exact contDiffAt_linkNormalGraphChart_of_contDiffOn_height B hsphere (v a) j
      (hCore j q.property) (hC2 a j)
  have hPush : ∀ᶠ V : W in 𝓝 0, ∀ a : I, height a = V → Good (v a) :=
    Filter.eventually_comap.mp hGood
  have hEvent : ∀ᶠ V : W in 𝓝 0, ∀ w, Rep V w → Good w := by
    filter_upwards [hPush] with V hV
    intro w hw
    exact hV ⟨(V, w), hw⟩ rfl
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hEvent
  refine ⟨ε, hε, ?_⟩
  intro V hV
  apply hBall V
  simpa only [Metric.mem_ball, dist_zero_right] using hV

end

end Schauder.Analyticity
