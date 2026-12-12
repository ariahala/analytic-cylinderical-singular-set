import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderFullCurvatureGraph
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderGeometricZeroSet
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySmoothMinimalParameter

/-! # The normalized analytic graph parametrizes the small geometric minimal links -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped NNReal Topology

private theorem exists_minimal_section_balls
    {E S T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [Zero T]
    {G : Type*} (sectionOf : S → G) (hinj : Function.Injective sectionOf)
    (P : G → Prop) (π : S →L[ℝ] E) (V : E → S) (M : S → T)
    (hgeom : ∀ᶠ W in 𝓝 0, M W = 0 ↔ P (sectionOf W))
    (hV : Tendsto V (𝓝 0) (𝓝 0)) (hA : ∀ᶠ b in 𝓝 0, AnalyticAt ℝ V b) (hπ : ∀ b, π (V b) = b)
    (hz : ∀ᶠ b in 𝓝 0, M (V b) = 0)
    (hu : ∀ᶠ W in 𝓝 0, M W = 0 ↔ W = V (π W)) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ AnalyticOnNhd ℝ V (ball 0 δ) ∧
      (∀ b ∈ ball 0 δ, P (sectionOf (V b))) ∧
      ∀ W ∈ ball 0 r, P (sectionOf W) ↔ ∃! b : ball (0 : E) δ, sectionOf (V b.val) = sectionOf W := by
  have hP : ∀ᶠ b in 𝓝 0, P (sectionOf (V b)) :=
    ((hV.eventually hgeom).and hz).mono fun _ h => h.1.mp h.2
  obtain ⟨δ, hδ, hPb⟩ := Metric.eventually_nhds_iff_ball.mp (hA.and hP)
  have small := (π.continuous.tendsto' 0 0 π.map_zero).eventually (ball_mem_nhds 0 hδ)
  have hnear := (hgeom.and hu).and small
  obtain ⟨r, hr, hWr⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨δ, r, hδ, hr, fun b hb => (hPb b hb).1, fun b hb => (hPb b hb).2, ?_⟩
  intro W hW
  obtain ⟨⟨hg, hU⟩, hcoord⟩ := hWr W hW
  constructor
  · intro hmin
    have he := hU.mp (hg.mpr hmin)
    refine ⟨⟨π W, hcoord⟩, congrArg sectionOf he.symm, ?_⟩
    intro b hb
    exact Subtype.ext ((hπ b.val).symm.trans (congrArg π (hinj hb)))
  · rintro ⟨b, hb, _⟩
    exact hb ▸ (hPb b.val b.property).2

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

attribute [local irreducible] holderHeightDegreeOneL holderCurvatureDegreeOneL
  linkDegreeOneHolderInclusion holderCurvatureComplementL

/-- Members of the normalized graph on one parameter ball are embedded minimal links.
Every sufficiently small compatible Hölder height represents a minimal graph exactly
when its physical normal section occurs for a unique parameter in that ball. -/
theorem IsNormalizedProjectedGraph.exists_isC2MinimalLinkGraph_balls
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (k : ℕ)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hGeo : RepresentsProjectedLinkCurvature C ε M)
    (V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α))
    (hV : IsNormalizedProjectedGraph (E := ↥(linkDegreeOneSubspace A k))
      (S := ↥(linkNormalHolderHeightSpace C α)) (T := ↥(linkNormalHolderCurvatureSpace C α))
      (Y := ↥(holderCurvatureDegreeOneL C α k).ker)
      (holderHeightDegreeOneL C hα k) (linkDegreeOneHolderInclusion C hsphere k hα) M
      (holderCurvatureComplementL C hsphere hα k) V)
    (hz : ∀ᶠ b in 𝓝 0, M (V b) = 0)
    (hu : ∀ᶠ W in 𝓝 0, M W = 0 ↔ W = V (holderHeightDegreeOneL C hα k W)) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ AnalyticOnNhd ℝ V (ball 0 δ) ∧
      (∀ (b : ↥(linkDegreeOneSubspace A k)), b ∈ ball 0 δ → isC2MinimalLinkGraph A (holderHeightSection C (V b))) ∧
      ∀ (W : ↥(linkNormalHolderHeightSpace C α)) (_ : W ∈ ball 0 r), isC2MinimalLinkGraph A (holderHeightSection C W) ↔
        ∃! b : ball (0 : ↥(linkDegreeOneSubspace A k)) δ, holderHeightSection C (V b.val) = holderHeightSection C W := by
  have geo := eventually_curvature_eq_zero_iff_isC2MinimalLinkGraph C hsphere hε hGeo
  have hs := geo.mono fun W h => h (holderHeightSection C W) (holderHeightSection_apply C W)
  have ht := hV.analyticAt.continuousAt.tendsto
  rw [hV.zero] at ht
  have classify := exists_minimal_section_balls (holderHeightSection (α := α) C)
    (holderHeightSection_injective C) (isC2MinimalLinkGraph A) (holderHeightDegreeOneL C hα k) V M
  have : CompleteSpace (linkNormalHolderHeightSpace C α) :=
    (isClosed_linkNormalHolderHeightSpace C α).completeSpace_coe
  have bounds := classify hs ht hV.analyticAt.eventually_analyticAt hV.parameter hz hu
  exact bounds

/-- On one parameter ball all represented sections are embedded minimal graphs.
The same ball gives unique parameters for small Hölder heights and for smooth
minimal competitors subject only to an enlarged-chart bound through order two. -/
def LocallyParametrizesMinimalLinkGraphs (C : AnnularChartCover A) {k : ℕ}
    (V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α)) : Prop :=
  ∃ δ r η : ℝ, 0 < δ ∧ 0 < r ∧ 0 < η ∧ AnalyticOnNhd ℝ V (ball 0 δ) ∧
    (∀ (b : ↥(linkDegreeOneSubspace A k)), b ∈ ball 0 δ → isC2MinimalLinkGraph A (holderHeightSection C (V b))) ∧
    (∀ (W : ↥(linkNormalHolderHeightSpace C α)) (_ : W ∈ ball 0 r), isC2MinimalLinkGraph A (holderHeightSection C W) ↔
      ∃! b : ball (0 : ↥(linkDegreeOneSubspace A k)) δ,
        holderHeightSection C (V b.val) = holderHeightSection C W) ∧
    ∀ v : SmoothNormalSection A, isC2MinimalLinkGraph A v.val →
      (∀ (j : Fin C.count) (m : Fin 3), ∀ p ∈ closedBall (C.center j) (2 * C.radius j),
        ‖iteratedFDeriv ℝ (m : ℕ) (fun q => (v.val (A.param (C.index j) q)).val) p‖ < η) →
      ∃! b : ball (0 : ↥(linkDegreeOneSubspace A k)) δ, holderHeightSection C (V b.val) = v.val

private theorem locallyParametrizes_of_balls
    (C : AnnularChartCover A) (hα : α ≤ 1) {k : ℕ}
    (V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α))
    (hboot : HasC2MinimalGraphHolderEstimate C hα)
    (hballs : ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ AnalyticOnNhd ℝ V (ball 0 δ) ∧
      (∀ (b : ↥(linkDegreeOneSubspace A k)), b ∈ ball 0 δ → isC2MinimalLinkGraph A (holderHeightSection C (V b))) ∧
      ∀ (W : ↥(linkNormalHolderHeightSpace C α)) (_ : W ∈ ball 0 r), isC2MinimalLinkGraph A (holderHeightSection C W) ↔
        ∃! b : ball (0 : ↥(linkDegreeOneSubspace A k)) δ, holderHeightSection C (V b.val) = holderHeightSection C W) :
    LocallyParametrizesMinimalLinkGraphs C V := by
  obtain ⟨δ, r, hδ, hr, hA, hmin, hclass⟩ := hballs
  obtain ⟨η, hη, hsmall⟩ := hboot.exists_smoothLinkHolderHeight_mem_ball hr
  refine ⟨δ, r, η, hδ, hr, hη, hA, hmin, hclass, ?_⟩
  intro v hv hjet
  have eqv := hclass (smoothLinkHolderHeight C hα v) (hsmall v hv hjet)
  rw [holderHeightSection_smoothLinkHolderHeight] at eqv
  exact eqv.mp hv

private theorem upgrade_normalized_family
    {R T X : Type*} {Pos : R → Prop} {Analytic Rep : R → T → Prop} {Zero Bij : T → Prop}
    {Graph Zeros All : T → X → Prop} {Geometric : X → Prop}
    (seed : ∃ r t, Pos r ∧ Analytic r t ∧ Zero t ∧ Rep r t ∧
      (Bij t → ∃ x, Graph t x ∧ Zeros t x ∧ All t x))
    (upgrade : ∀ r t, Pos r → Analytic r t → Zero t → Rep r t → Bij t →
      ∀ x, Graph t x → Zeros t x → All t x → Geometric x) :
    ∃ r t, Pos r ∧ Analytic r t ∧ Zero t ∧ Rep r t ∧
      (Bij t → ∃ x, Graph t x ∧ Geometric x) := by
  obtain ⟨r, t, hr, ha, hz, hp, h⟩ := seed
  refine ⟨r, t, hr, ha, hz, hp, fun hb => ?_⟩
  obtain ⟨x, hg, hzero, hall⟩ := h hb
  exact ⟨x, hg, upgrade r t hr ha hz hp hb x hg hzero hall⟩

set_option cleanup.letToHave false in
/-- Directional integrability and the complementary Hölder inverse give a normalized
analytic family of embedded minimal links. Smooth minimal competitors that are
small through order two have a unique parameter in the same parameter ball. -/
theorem exists_normalized_geometric_minimalLinkFamily
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) {k : ℕ}
    (hk : k = l + 1) (hmin : is_minimal_spherical_link A) (hα₀ : 0 < α)
    (hint : DegreeOneIntegrable A k) :
    ∃ (ε : ℝ) (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α),
      0 < ε ∧ AnalyticOnNhd ℝ M (ball 0 ε) ∧ M 0 = 0 ∧ RepresentsProjectedLinkCurvature C ε M ∧
      (Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα k M) →
        ∃ V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α),
          IsNormalizedProjectedGraph (E := ↥(linkDegreeOneSubspace A k))
            (S := ↥(linkNormalHolderHeightSpace C α)) (T := ↥(linkNormalHolderCurvatureSpace C α))
            (Y := ↥(holderCurvatureDegreeOneL C α k).ker)
            (holderHeightDegreeOneL C hα k) (linkDegreeOneHolderInclusion C hsphere k hα) M
            (holderCurvatureComplementL C hsphere hα k) V ∧ LocallyParametrizesMinimalLinkGraphs C V) := by
  let S := ↥(linkNormalHolderHeightSpace C α)
  let T := ↥(linkNormalHolderCurvatureSpace C α)
  let E := ↥(linkDegreeOneSubspace A k)
  let π := holderHeightDegreeOneL C hα k
  let Graph (M : S → T) (V : E → S) := IsNormalizedProjectedGraph
    (E := E) (S := S) (T := T) (Y := ↥(holderCurvatureDegreeOneL C α k).ker)
    π (linkDegreeOneHolderInclusion C hsphere k hα) M (holderCurvatureComplementL C hsphere hα k) V
  let Zeros (M : S → T) (V : E → S) := ∀ᶠ b in 𝓝 0, M (V b) = 0
  let All (M : S → T) (V : E → S) := ∀ᶠ W in 𝓝 0, M W = 0 ↔ W = V (π W)
  have seed := exists_holderProjectedLinkCurvature_implicitGraph_of_integrable C hsphere hα hk hmin hα₀ hint
  have transfer := upgrade_normalized_family (R := ℝ) (T := S → T) (X := E → S)
    (Pos := fun ε => 0 < ε) (Analytic := fun ε M => AnalyticOnNhd ℝ M (ball 0 ε))
    (Zero := fun M => M 0 = 0) (Rep := RepresentsProjectedLinkCurvature C)
    (Bij := fun M => Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα k M))
    (Graph := Graph) (Zeros := Zeros) (All := All) (Geometric := LocallyParametrizesMinimalLinkGraphs C)
  have improve := transfer seed
  apply improve
  intro ε M hε hM hz hGeo hbij V hV hzero hall
  have boot := hasC2MinimalGraphHolderEstimate_of_complementary_bijective C hsphere hα hα₀ hk M hε
    (hM 0 (mem_ball_self hε)) hz hGeo hbij
  have balls := IsNormalizedProjectedGraph.exists_isC2MinimalLinkGraph_balls C hsphere hα k M hε hGeo V
  have classified := balls hV hzero hall
  exact locallyParametrizes_of_balls C hα V boot classified

end Schauder.Analyticity
