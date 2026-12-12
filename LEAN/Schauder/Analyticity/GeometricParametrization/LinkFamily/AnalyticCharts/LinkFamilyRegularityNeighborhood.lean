import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2ExhaustionNeighborhood
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherImplicitGraph
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyNearbyComplementaryIsomorphism

/-! # One parameter ball for C² uniqueness and the complementary derivative -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped NNReal Topology

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

attribute [local irreducible] holderHeightDegreeOneL holderCurvatureDegreeOneL
  linkDegreeOneHolderInclusion holderCurvatureComplementL

set_option cleanup.letToHave false in
set_option maxHeartbeats 3200000 in
/-- On one smaller parameter ball the normalized analytic family still
exhausts a fixed C² neighborhood. At each family height the complementary
curvature derivative is invertible and the projected equation is locally unique. -/
theorem exists_normalized_minimalLinkFamily_with_complementary_isomorphisms
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hint : DegreeOneIntegrable A k) :
    ∃ (ε : ℝ) (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α),
      0 < ε ∧ AnalyticOnNhd ℝ M (ball 0 ε) ∧ M 0 = 0 ∧ RepresentsProjectedLinkCurvature C ε M ∧
      ∃ V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α),
        IsNormalizedProjectedGraph (E := ↥(linkDegreeOneSubspace A k))
          (S := ↥(linkNormalHolderHeightSpace C α)) (T := ↥(linkNormalHolderCurvatureSpace C α))
          (Y := ↥(holderCurvatureDegreeOneL C α k).ker)
          (holderHeightDegreeOneL C hα₁.le k) (linkDegreeOneHolderInclusion C hsphere k hα₁.le) M
          (holderCurvatureComplementL C hsphere hα₁.le k) V ∧
        ∃ (ρ : ℝ) (K : Fin A.count → Set (Vec l)) (η : ℝ), 0 < ρ ∧ 0 < η ∧
          AnalyticOnNhd ℝ V (ball 0 ρ) ∧
          (∀ b ∈ ball 0 ρ, isC2MinimalLinkGraph A (holderHeightSection C (V b)) ∧
            V b ∈ ball 0 ε ∧
            (holderComplementaryCurvatureDerivativeAt C hsphere hα₁.le k M (V b)).IsInvertible ∧
            holderCurvatureComplementL C hsphere hα₁.le k (M (V b)) = 0 ∧
            ∀ᶠ W in 𝓝 (V b), holderCurvatureComplementL C hsphere hα₁.le k (M W) = 0 ↔
              W = V (holderHeightDegreeOneL C hα₁.le k W)) ∧
          (∀ i, IsCompact (K i) ∧ K i ⊆ (A.param i).source) ∧
          (∀ θ : Γ, ∃ i, θ ∈ (A.param i) '' interior (K i)) ∧
          ∀ v : NormalSection Γ, isC2MinimalLinkGraph A v →
            (∀ (i : Fin A.count) (m : ℕ), m ≤ 2 → ∀ p ∈ K i,
              ‖iteratedFDeriv ℝ m (fun q => (v (A.param i q)).val) p‖ < η) →
            ∃! b : ball (0 : ↥(linkDegreeOneSubspace A k)) ρ, holderHeightSection C (V b.val) = v := by
  obtain ⟨ε, M, hε, hM, hzero, hGeo, V, hV, hExhaust⟩ :=
    exists_normalized_minimalLinkFamily_exhausting_c2 C hsphere hk hmin hα₀ hα₁ hint
  have hM₀ : AnalyticAt ℝ M 0 := hM 0 (mem_ball_self hε)
  have hbij : Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα₁.le k M) :=
    (C.bijective_and_norm_le_holderComplementaryCurvatureDerivative
      hsphere k hk hα₀ hα₁ M hε hM₀ hGeo).1
  have hbound := exists_c2MinimalLinkGraph_uniform_holder_estimate C hmin hsphere hα₀ hα₁
    hk M hε hM₀ hzero hGeo hbij
  obtain ⟨r, hr, hinv⟩ := C.exists_ball_holderComplementaryCurvatureDerivativeAt_isInvertible
    hsphere k hk hα₀ hα₁ M hε hM₀ hGeo
  have hV₀ : Tendsto V (𝓝 0) (𝓝 0) := by
    rw [← hV.zero]
    exact hV.analyticAt.continuousAt
  let _ : CompleteSpace (linkNormalHolderHeightSpace C α) :=
    (isClosed_linkNormalHolderHeightSpace C α).completeSpace_coe
  obtain ⟨U, hU, hU₀, _, hProjected, hUnique⟩ := hV.exists_open_projected_graph_neighborhood
  have hP : ∀ᶠ b in 𝓝 0,
      V b ∈ ball 0 ε ∧
      (holderComplementaryCurvatureDerivativeAt C hsphere hα₁.le k M (V b)).IsInvertible ∧
      holderCurvatureComplementL C hsphere hα₁.le k (M (V b)) = 0 ∧
      ∀ᶠ W in 𝓝 (V b), holderCurvatureComplementL C hsphere hα₁.le k (M W) = 0 ↔
        W = V (holderHeightDegreeOneL C hα₁.le k W) := by
    filter_upwards [hV₀.eventually (ball_mem_nhds 0 hε),
      hV₀.eventually (ball_mem_nhds 0 hr), hU.mem_nhds hU₀] with b hb hbr hbU
    exact ⟨hb, hinv (V b) hbr, hProjected b hbU, hUnique b hbU⟩
  exact ⟨ε, M, hε, hM, hzero, hGeo, V, hV,
    hExhaust.exists_ball_with_property C (holderHeightDegreeOneL C hα₁.le k) hV.parameter hbound hP⟩

end Schauder.Analyticity
