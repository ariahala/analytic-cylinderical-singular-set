import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2MinimalGraphExhaustion
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphSpatialRegularity
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilySpatialChartCover

/-! # Third spatial derivatives of the nearby family of minimal links -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped NNReal Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- Every minimal height in a fixed ball of compatible Hölder heights is
spatially C³. This holds for the physical height and for the embedded graph. -/
theorem exists_holderHeightSection_contDiffOn_three (C : AnnularChartCover A)
    (hmin : is_minimal_spherical_link A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : linkNormalHolderHeightSpace C α,
      ‖W‖ < ε → isC2MinimalLinkGraph A (holderHeightSection C W) →
      ∀ i, ContDiffOn ℝ 3 (fun q => (holderHeightSection C W (A.param i q)).val) (A.param i).source ∧
        ContDiffOn ℝ 3 (fun q => (linkNormalGraphChart A (holderHeightSection C W) i q).val)
          (A.param i).source := by
  apply C.exists_spatial_regularity_radius 3
  intro j
  let K := closedBall (C.center j) (C.radius j)
  have hsub : K ⊆ (A.param (C.index j)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
  obtain ⟨δ, hδ, h⟩ := exists_c2MinimalLinkGraph_contDiffOn_three A hmin (C.index j) (isCompact_closedBall _ _) hsub
  refine ⟨δ, hδ, fun v hv hsmall => ?_⟩
  exact (h v hv hsmall).mono (interior_maximal ball_subset_closedBall isOpen_ball)

/-- A local regularity improvement holds throughout a smaller parameter ball
of an analytic family that starts at zero height. -/
theorem exists_analytic_ball_of_regularity_near_zero
    {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] (V : E → S) (P Q : S → Prop)
    (hzero : V 0 = 0) {R : ℝ} (hR : 0 < R) (hA : AnalyticOnNhd ℝ V (ball 0 R))
    (hP : ∀ b ∈ ball 0 R, P (V b)) (reg : ∃ ε : ℝ, 0 < ε ∧ ∀ w, ‖w‖ < ε → P w → Q w) :
    ∃ ρ : ℝ, 0 < ρ ∧ AnalyticOnNhd ℝ V (ball 0 ρ) ∧ ∀ b ∈ ball 0 ρ, P (V b) ∧ Q (V b) := by
  obtain ⟨ε, hε, hQ⟩ := reg
  have ht := (hA 0 (mem_ball_self hR)).continuousAt.tendsto
  rw [hzero] at ht
  have hn := ht.norm
  rw [norm_zero] at hn
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hn.eventually_lt_const hε)
  have hsub : ball (0 : E) (min R ρ) ⊆ ball 0 R := ball_subset_ball (min_le_left _ _)
  refine ⟨min R ρ, lt_min hR hρ, hA.mono hsub, ?_⟩
  intro b hb
  exact ⟨hP b (hsub hb), hQ (V b) (hball b (ball_subset_ball (min_le_right _ _) hb)) (hP b (hsub hb))⟩

set_option cleanup.letToHave false in
/-- On a single positive parameter ball around zero, every member of the
normalized family has C³ height and C³ embedded graph charts. -/
theorem ExhaustsC2SmallMinimalLinkGraphs.exists_ball_contDiffOn_three
    (C : AnnularChartCover A) (hmin : is_minimal_spherical_link A) {k : ℕ}
    {V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α)}
    (hV : ExhaustsC2SmallMinimalLinkGraphs C V) (hzero : V 0 = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ AnalyticOnNhd ℝ V (ball 0 ρ) ∧
      ∀ b ∈ ball 0 ρ, isC2MinimalLinkGraph A (holderHeightSection C (V b)) ∧
        ∀ i, ContDiffOn ℝ 3 (fun q => (holderHeightSection C (V b) (A.param i q)).val)
          (A.param i).source ∧ ContDiffOn ℝ 3
            (fun q => (linkNormalGraphChart A (holderHeightSection C (V b)) i q).val) (A.param i).source := by
  let P (W : linkNormalHolderHeightSpace C α) := isC2MinimalLinkGraph A (holderHeightSection C W)
  let Q (W : linkNormalHolderHeightSpace C α) := ∀ i,
    ContDiffOn ℝ 3 (fun q => (holderHeightSection C W (A.param i q)).val) (A.param i).source ∧
    ContDiffOn ℝ 3 (fun q => (linkNormalGraphChart A (holderHeightSection C W) i q).val) (A.param i).source
  have data := hV.choose_spec.choose_spec.choose_spec
  have reg := exists_holderHeightSection_contDiffOn_three (α := α) C hmin
  exact exists_analytic_ball_of_regularity_near_zero V P Q hzero data.1 data.2.2.1 data.2.2.2.1 reg

end Schauder.Analyticity
