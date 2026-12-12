import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureSplitting
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphChartTransfer
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphHolderConvergence
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyNormalizedImplicitGraph

/-! # The complementary implicit graph on a spherical link

The degree-one coordinate uses the angular orthogonal projection. For a link
of dimension `l = k - 1`, the linearized curvature kills its degree-one lift.
The remaining linear input is invertibility on the complementary Hölder spaces.
-/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal Topology

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}
variable (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1)

include hsphere in
set_option maxHeartbeats 1000000 in
/-- Transfer the manuscript's integrating curves to zeros of the Hölder map.
The uniform minimal-graph estimate supplies convergence in the height norm. -/
theorem DegreeOneIntegrable.hasNormalizedZeroCurves_of_minimalGraph_bootstrap {k : ℕ}
    (hint : DegreeOneIntegrable A k)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hGeo : RepresentsProjectedLinkCurvature C ε M)
    (hboot : HasMinimalGraphHolderEstimate C hα) :
    HasNormalizedZeroCurves (holderHeightDegreeOneL C hα k) M := by
  intro ζ
  obtain ⟨w, b, _, hb₀, hmin, hC2, hparam, hvel⟩ :=
    DegreeOneIntegrable.exists_normalized_curve (A := A) (k := k) hint hsphere ζ
  have ht : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ioo (-1 : ℝ) 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
  let W (t : ℝ) : linkNormalHolderHeightSpace C α := smoothLinkHolderHeight C hα (w t)
  have hm : ∀ᶠ t in 𝓝 0, isMinimalLinkGraph A (w t) :=
    ht.mono fun t h => hmin t h
  have hw : Tendsto W (𝓝 0) (𝓝 0) := hboot.tendsto hC2 hm
  have hπ : (fun t => holderHeightDegreeOneL C hα k (W t)) =ᶠ[𝓝 0] b := by
    refine ht.mono fun t h => ?_
    exact (normalizedLinkParameter_iff_smoothLinkHolderHeight C hsphere hα k (w t) (b t)).mp (hparam t h)
  refine ⟨W, hw, hπ.self_of_nhds.trans hb₀, hvel.congr_of_eventuallyEq hπ, ?_⟩
  have hsmall : ∀ᶠ t in 𝓝 0, W t ∈ ball 0 ε :=
    hw.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
  filter_upwards [hm, hsmall] with t hmt hWt
  apply Subtype.ext
  funext j
  apply HolderSpace.ext
  intro p
  have hp : (p : Vec l) ∈ (A.param (C.index j)).source :=
    (C.good j).2 (closedBall_subset_closedBall
      (le_mul_of_one_le_left (C.good j).1.le (by norm_num)) p.property)
  have hrep (i : Fin C.count) (q : C.heightChartOpens i) :
      ((w t).val (A.param (C.index i) q)).val = (W t).val i q :=
    (smoothLinkHolderHeight_apply C hα (w t) i q).symm
  have hC2min : isC2MinimalLinkGraph A (w t).val :=
    isC2MinimalLinkGraph_of_isMinimalLinkGraph A (w t) hmt
  have hz := projectedLinkMeanCurvatureInChart_eq_zero_of_isC2MinimalLinkGraph A hC2min hp
  change (M (W t)).val j p = (0 : Vec d)
  exact (hGeo (W t) hWt (w t).val hrep j p).trans (congrArg Subtype.val hz)

attribute [local irreducible] holderHeightDegreeOneL holderCurvatureDegreeOneL
  linkDegreeOneHolderInclusion holderCurvatureComplementL

set_option cleanup.letToHave false in
set_option maxHeartbeats 3000000 in
/-- The actual mean-curvature operator has a normalized analytic solution graph
once its complementary Hölder derivative is an isomorphism. Integrating curves
then identify all nearby zeros of the full curvature equation. -/
theorem exists_holderProjectedLinkCurvature_implicitGraph {k : ℕ} (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα₀ : 0 < α) :
    let π := holderHeightDegreeOneL C hα k
    let I := linkDegreeOneHolderInclusion C hsphere k hα
    let Q := holderCurvatureComplementL C hsphere hα k
    ∃ (ε : ℝ) (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α),
      0 < ε ∧ AnalyticOnNhd ℝ M (ball 0 ε) ∧ M 0 = 0 ∧ RepresentsProjectedLinkCurvature C ε M ∧
      (Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα k M) →
        ∃ V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α),
          IsNormalizedProjectedGraph (E := ↥(linkDegreeOneSubspace A k))
            (S := ↥(linkNormalHolderHeightSpace C α)) (T := ↥(linkNormalHolderCurvatureSpace C α))
            (Y := ↥(holderCurvatureDegreeOneL C α k).ker) π I M Q V ∧ (DegreeOneIntegrable A k →
          HasMinimalGraphHolderEstimate C hα →
          (∀ᶠ b in 𝓝 0, M (V b) = 0) ∧ ∀ᶠ s in 𝓝 0, M s = 0 ↔ s = V (π s))) := by
  let _ : CompleteSpace (linkNormalHolderHeightSpace C α) :=
    (isClosed_linkNormalHolderHeightSpace C α).completeSpace_coe
  let _ : CompleteSpace (linkNormalHolderCurvatureSpace C α) :=
    (isClosed_linkNormalHolderCurvatureSpace C α).completeSpace_coe
  let _ : CompleteSpace (holderCurvatureDegreeOneL C α k).ker :=
    (holderCurvatureDegreeOneL C α k).isClosed_ker.completeSpace_coe
  let _ : FiniteDimensional ℝ ↥(linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hsphere k
  obtain ⟨ε, M, hε, hM, hGeo, hz⟩ :=
    exists_analyticOnNhd_projectedMeanCurvature_on_normalHolderSections A C hsphere hα hα₀
  refine ⟨ε, M, hε, hM, hz hmin, hGeo, ?_⟩
  intro hbij
  have hM₀ := hM 0 (mem_ball_self hε)
  have hkill (b : ↥(linkDegreeOneSubspace A k)) :
      holderCurvatureComplementL C hsphere hα k
        (fderiv ℝ M 0 (linkDegreeOneHolderInclusion C hsphere k hα b)) = 0 := by
    rw [fderiv_projectedLinkCurvature_degreeOne_inclusion C hsphere hα hk M hε hM₀ hGeo, map_zero]
  let π := holderHeightDegreeOneL C hα k
  let I := linkDegreeOneHolderInclusion C hsphere k hα
  let Q := holderCurvatureComplementL C hsphere hα k
  have hb : Function.Bijective ((Q.comp (fderiv ℝ M 0)).comp π.ker.subtypeL) := hbij
  have solved := exists_normalizedProjectedGraph_of_bijective
    (E := ↥(linkDegreeOneSubspace A k)) (S := ↥(linkNormalHolderHeightSpace C α))
    (T := ↥(linkNormalHolderCurvatureSpace C α)) (Y := ↥(holderCurvatureDegreeOneL C α k).ker)
    (π := π) (I := I) (hπ := holderHeightDegreeOneL_inclusion C hsphere hα k)
    (M := M) (Q := Q) (hM := hM₀) (hM₀ := hz hmin) (hker := hkill) (hbij := hb)
  obtain ⟨V, hV, hfull⟩ := solved
  exact ⟨V, hV, fun hint hboot => hfull
    (DegreeOneIntegrable.hasNormalizedZeroCurves_of_minimalGraph_bootstrap C hsphere hα hint M hε hGeo hboot)⟩

end

end Schauder.Analyticity
