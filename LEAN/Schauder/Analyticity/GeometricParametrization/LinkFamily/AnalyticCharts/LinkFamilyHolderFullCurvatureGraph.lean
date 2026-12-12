import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderImplicitGraph
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphBootstrap

/-! # The full curvature zero set under directional integrability -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped NNReal Topology

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private theorem exists_full_graph_of_bootstrap
    {R T V : Type*} {Pos : R → Prop} {Analytic Rep : R → T → Prop} {Zero Bij : T → Prop}
    {Graph Full : T → V → Prop} {Integrable Bootstrap : Prop}
    (existsGraph : ∃ r t, Pos r ∧ Analytic r t ∧ Zero t ∧ Rep r t ∧
      (Bij t → ∃ v, Graph t v ∧ (Integrable → Bootstrap → Full t v)))
    (integrable : Integrable)
    (bootstrap : ∀ r t, Pos r → Analytic r t → Zero t → Rep r t → Bij t → Bootstrap) :
    ∃ r t, Pos r ∧ Analytic r t ∧ Zero t ∧ Rep r t ∧
      (Bij t → ∃ v, Graph t v ∧ Full t v) := by
  obtain ⟨r, t, hr, hA, h0, hG, h⟩ := existsGraph
  refine ⟨r, t, hr, hA, h0, hG, fun hb => ?_⟩
  obtain ⟨v, hv, hfull⟩ := h hb
  exact ⟨v, hv, hfull integrable (bootstrap r t hr hA h0 hG hb)⟩

attribute [local irreducible] holderHeightDegreeOneL holderCurvatureDegreeOneL
  linkDegreeOneHolderInclusion holderCurvatureComplementL

set_option cleanup.letToHave false in
/-- Under directional integrability and complementary Hölder invertibility,
the normalized analytic graph parametrizes all nearby zeros of the full curvature. -/
theorem exists_holderProjectedLinkCurvature_implicitGraph_of_integrable
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) {k : ℕ} (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα₀ : 0 < α) (hint : DegreeOneIntegrable A k) :
    let π := holderHeightDegreeOneL C hα k
    let I := linkDegreeOneHolderInclusion C hsphere k hα
    let Q := holderCurvatureComplementL C hsphere hα k
    ∃ (ε : ℝ) (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α),
      0 < ε ∧ AnalyticOnNhd ℝ M (ball 0 ε) ∧ M 0 = 0 ∧ RepresentsProjectedLinkCurvature C ε M ∧
      (Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα k M) →
        ∃ V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α),
          IsNormalizedProjectedGraph (E := ↥(linkDegreeOneSubspace A k))
            (S := ↥(linkNormalHolderHeightSpace C α)) (T := ↥(linkNormalHolderCurvatureSpace C α))
            (Y := ↥(holderCurvatureDegreeOneL C α k).ker) π I M Q V ∧
          (∀ᶠ b in 𝓝 0, M (V b) = 0) ∧ ∀ᶠ s in 𝓝 0, M s = 0 ↔ s = V (π s)) := by
  let π := holderHeightDegreeOneL C hα k
  let I := linkDegreeOneHolderInclusion C hsphere k hα
  let Q := holderCurvatureComplementL C hsphere hα k
  let S := ↥(linkNormalHolderHeightSpace C α)
  let T := ↥(linkNormalHolderCurvatureSpace C α)
  let E := ↥(linkDegreeOneSubspace A k)
  let Op := S → T
  let Graph (M : Op) (V : E → S) := IsNormalizedProjectedGraph
    (E := E) (S := S) (T := T) (Y := ↥(holderCurvatureDegreeOneL C α k).ker) π I M Q V
  let Full (M : Op) (V : E → S) := (∀ᶠ b in 𝓝 0, M (V b) = 0) ∧
    ∀ᶠ s in 𝓝 0, M s = 0 ↔ s = V (π s)
  have seed := exists_holderProjectedLinkCurvature_implicitGraph C hsphere hα hk hmin hα₀
  have upgrade := exists_full_graph_of_bootstrap (R := ℝ) (T := Op) (V := E → S)
    (Pos := fun ε => 0 < ε) (Analytic := fun ε M => AnalyticOnNhd ℝ M (ball 0 ε))
    (Zero := fun M => M 0 = 0) (Rep := RepresentsProjectedLinkCurvature C)
    (Bij := fun M => Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα k M))
    (Graph := Graph) (Full := Full) (Integrable := DegreeOneIntegrable A k)
    (Bootstrap := HasMinimalGraphHolderEstimate C hα)
  have applyBootstrap := upgrade seed hint
  have boot (ε : ℝ) (M : Op) (hε : 0 < ε) (hM : AnalyticOnNhd ℝ M (ball 0 ε))
      (hz : M 0 = 0) (hGeo : RepresentsProjectedLinkCurvature C ε M)
      (hbij : Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα k M)) :=
    hasMinimalGraphHolderEstimate_of_complementary_bijective C hsphere hα hα₀ hk M hε
      (hM 0 (mem_ball_self hε)) hz hGeo hbij
  have solved := applyBootstrap boot
  exact solved

end Schauder.Analyticity
