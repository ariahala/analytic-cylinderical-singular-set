import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartCurvatureZero
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMinimalGraphAtlas
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureSplitting
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightSection

/-! # Zeros of the Hölder curvature operator are embedded minimal links -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private theorem curvature_eq_zero_iff_on_cores
    (C : AnnularChartCover A) {ε : ℝ}
    {M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α}
    (hGeo : RepresentsProjectedLinkCurvature C ε M)
    (W : linkNormalHolderHeightSpace C α) (hW : W ∈ ball 0 ε) (v : NormalSection Γ)
    (hrep : ∀ j (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = W.val j q) :
    M W = 0 ↔ ∀ j (p : C.curvatureChartCore j),
      projectedLinkMeanCurvatureInChart A v (C.index j) p = 0 := by
  constructor
  · intro h j p
    apply Subtype.ext
    have hv := hGeo W hW v hrep j p
    rw [h] at hv
    exact hv.symm
  · intro h
    apply Subtype.ext
    funext j
    apply HolderSpace.ext
    intro p
    exact (hGeo W hW v hrep j p).trans (congrArg Subtype.val (h j p))

/-- For all sufficiently small compatible heights, the projected Hölder curvature
vanishes exactly when the section they represent defines an embedded minimal graph
in the sphere. The neighborhood works for every represented section. -/
theorem eventually_curvature_eq_zero_iff_isC2MinimalLinkGraph
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {ε : ℝ} (hε : 0 < ε)
    {M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α}
    (hGeo : RepresentsProjectedLinkCurvature C ε M) :
    ∀ᶠ W : ↥(linkNormalHolderHeightSpace C α) in 𝓝 0, ∀ v : NormalSection Γ,
      (∀ j (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = W.val j q) →
      (M W = 0 ↔ isC2MinimalLinkGraph A v) := by
  obtain ⟨r, hr, hreg⟩ := exists_normalGraph_regular_on_chart_cover (α := α) A C hsphere
  obtain ⟨s, hs, hproj⟩ := exists_projectedLinkMeanCurvatureInChart_eq_zero_iff_on_chart_cover
    (α := α) A C hsphere
  filter_upwards [ball_mem_nhds (0 : ↥(linkNormalHolderHeightSpace C α)) hε,
    ball_mem_nhds (0 : ↥(linkNormalHolderHeightSpace C α)) hr,
    ball_mem_nhds (0 : ↥(linkNormalHolderHeightSpace C α)) hs] with W hW hWr hWs
  intro v hrep
  rw [curvature_eq_zero_iff_on_cores C hGeo W hW v hrep]
  have hregular := hreg W.val (mem_ball_zero_iff.mp hWr) v hrep
  have hzero := hproj W.val (mem_ball_zero_iff.mp hWs) v hrep
  constructor
  · intro hz
    apply isC2MinimalLinkGraph_of_sphericalChartMeanCurvature_eq_zero_on_cover A hsphere v hregular.1
    intro θ
    obtain ⟨j, p, hp, hθ⟩ := C.covers θ
    let q : C.curvatureChartCore j := ⟨p, ball_subset_closedBall hp⟩
    have hΩ : p ∈ (C.heightChartOpens j : Set (Vec l)) := (C.coreToHeight j q).property
    have hsrc := (C.good j).2 (ball_subset_closedBall hΩ)
    refine ⟨C.index j, p, hsrc, hθ, ?_, (hregular.2 j q).2, (hzero j q).mp (hz j q)⟩
    exact ((W.val j).contDiffOn (hrep j)).contDiffAt ((C.heightChartOpens j).isOpen.mem_nhds hΩ)
  · intro hv j p
    have hp : p.val ∈ (A.param (C.index j)).source :=
      (C.good j).2 (ball_subset_closedBall (C.coreToHeight j p).property)
    exact projectedLinkMeanCurvatureInChart_eq_zero_of_isC2MinimalLinkGraph A hv hp

end Schauder.Analyticity
