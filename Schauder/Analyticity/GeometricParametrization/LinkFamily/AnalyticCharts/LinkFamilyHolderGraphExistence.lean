import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryHolderIsomorphism
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderImplicitGraph
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphBootstrap

/-! # The normalized analytic link graph for the manuscript's Hölder range -/

namespace Schauder.Analyticity

open Filter Metric
open scoped NNReal Topology

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

attribute [local irreducible] holderHeightDegreeOneL holderCurvatureDegreeOneL
  linkDegreeOneHolderInclusion holderCurvatureComplementL

set_option cleanup.letToHave false in
set_option maxHeartbeats 3200000 in
/-- The complementary Hölder isomorphism gives the normalized analytic graph of
the geometric projected curvature for `0 < α < 1`. Under directional integrability,
the same graph describes all nearby zeros of the full curvature. -/
theorem exists_holderProjectedLinkCurvature_implicitGraph_of_lt_one
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα₀ : 0 < α) (hα₁ : α < 1) :
    let π := holderHeightDegreeOneL C hα₁.le k
    let I := linkDegreeOneHolderInclusion C hsphere k hα₁.le
    let Q := holderCurvatureComplementL C hsphere hα₁.le k
    ∃ (ε : ℝ) (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α),
      0 < ε ∧ AnalyticOnNhd ℝ M (ball 0 ε) ∧ M 0 = 0 ∧ RepresentsProjectedLinkCurvature C ε M ∧
      ∃ V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α),
        IsNormalizedProjectedGraph (E := ↥(linkDegreeOneSubspace A k))
          (S := ↥(linkNormalHolderHeightSpace C α)) (T := ↥(linkNormalHolderCurvatureSpace C α))
          (Y := ↥(holderCurvatureDegreeOneL C α k).ker) π I M Q V ∧
        (DegreeOneIntegrable A k →
          (∀ᶠ b in 𝓝 0, M (V b) = 0) ∧ ∀ᶠ s in 𝓝 0, M s = 0 ↔ s = V (π s)) := by
  obtain ⟨ε, M, hε, hM, hzero, hGeo, hGraph⟩ :=
    exists_holderProjectedLinkCurvature_implicitGraph C hsphere hα₁.le hk hmin hα₀
  have hM₀ : AnalyticAt ℝ M 0 := hM 0 (mem_ball_self hε)
  have hbij : Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα₁.le k M) :=
    (C.bijective_and_norm_le_holderComplementaryCurvatureDerivative
      hsphere k hk hα₀ hα₁ M hε hM₀ hGeo).1
  have hboot : HasMinimalGraphHolderEstimate C hα₁.le :=
    hasMinimalGraphHolderEstimate_of_complementary_bijective
      C hsphere hα₁.le hα₀ hk M hε hM₀ hzero hGeo hbij
  obtain ⟨V, hV, hfull⟩ := hGraph hbij
  exact ⟨ε, M, hε, hM, hzero, hGeo, V, hV, fun hint => hfull hint hboot⟩

end Schauder.Analyticity
