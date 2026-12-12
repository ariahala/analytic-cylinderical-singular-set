import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2CompetitorNeighborhood
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2MinimalGraphEstimate
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryHolderIsomorphism
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderMinimalFamily

/-! # The normalized Hölder family exhausts the C²-small minimal links -/

namespace Schauder.Analyticity

open Metric Set
open scoped NNReal

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

attribute [local irreducible] holderHeightDegreeOneL holderCurvatureDegreeOneL
  linkDegreeOneHolderInclusion holderCurvatureComplementL

/-- One parameter ball consists of embedded minimal links and contains a unique
parameter for every competitor in a fixed order-two neighborhood on the atlas. -/
def ExhaustsC2SmallMinimalLinkGraphs (C : AnnularChartCover A) {k : ℕ}
    (V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α)) : Prop :=
  ∃ (ρ : ℝ) (K : Fin A.count → Set (Vec l)) (η : ℝ), 0 < ρ ∧ 0 < η ∧
    AnalyticOnNhd ℝ V (ball 0 ρ) ∧
    (∀ b ∈ ball 0 ρ, isC2MinimalLinkGraph A (holderHeightSection C (V b))) ∧
    (∀ i, IsCompact (K i) ∧ K i ⊆ (A.param i).source) ∧
    (∀ θ : Γ, ∃ i, θ ∈ (A.param i) '' interior (K i)) ∧
    ∀ v : NormalSection Γ, isC2MinimalLinkGraph A v →
      (∀ (i : Fin A.count) (m : ℕ), m ≤ 2 → ∀ p ∈ K i,
        ‖iteratedFDeriv ℝ m (fun q => (v (A.param i q)).val) p‖ < η) →
      ∃! b : ball (0 : ↥(linkDegreeOneSubspace A k)) ρ, holderHeightSection C (V b.val) = v

private theorem exhaustsC2_of_uniform_bound
    (C : AnnularChartCover A) {k : ℕ}
    (V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α))
    (hloc : LocallyParametrizesMinimalLinkGraphs C V)
    (bound : ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ (v : NormalSection Γ) (η : ℝ),
      isC2MinimalLinkGraph A v → 0 < η → η < δ →
      (∀ (j : Fin C.count) (m : Fin 3), ∀ p ∈ closedBall (C.center j) (2 * C.radius j),
        ‖iteratedFDeriv ℝ (m : ℕ) (fun q => (v (A.param (C.index j) q)).val) p‖ < η) →
      ∃ W : linkNormalHolderHeightSpace C α, holderHeightSection C W = v ∧ ‖W‖ ≤ B * η) :
    ExhaustsC2SmallMinimalLinkGraphs C V := by
  obtain ⟨ρ, r, _, hρ, hr, _, hA, hgeom, hclass, _⟩ := hloc
  obtain ⟨B, δ, hB, hδ, hbound⟩ := bound
  obtain ⟨K, hK, hcover, hdouble⟩ := C.exists_compact_cores_containing_doubled_balls
  let η := min (δ / 2) (r / B / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos (div_pos hr hB))
  have hηδ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hηr : B * η < r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hB).mp ((min_le_right _ _).trans_lt (half_lt_self (div_pos hr hB)))
  refine ⟨ρ, K, η, hρ, hη, hA, hgeom, hK, hcover, ?_⟩
  intro v hv hjet
  obtain ⟨W, heq, hW⟩ := hbound v η hv hη hηδ (fun j m p hp =>
    hjet (C.index j) m (by omega) p (hdouble j hp))
  have hWr : W ∈ ball 0 r := by
    change dist W.val (0 : LinkHolderChartHeights C α) < r
    rw [dist_zero_right]
    exact hW.trans_lt hηr
  have hclassW := hclass W hWr
  rw [heq] at hclassW
  exact hclassW.mp hv

private theorem extend_family_classification
    {T X : Type*} {Pos : ℝ → Prop} {Analytic Rep : ℝ → T → Prop} {Zero : T → Prop} {Bij : T → Prop}
    {Graph : T → X → Prop} {Old New : X → Prop}
    (seed : ∃ r t, Pos r ∧ Analytic r t ∧ Zero t ∧ Rep r t ∧ (Bij t → ∃ x, Graph t x ∧ Old x))
    (bijective : ∀ r t, Pos r → Analytic r t → Rep r t → Bij t)
    (extend : ∀ r t, Pos r → Analytic r t → Zero t → Rep r t → Bij t → ∀ x, Old x → New x) :
    ∃ r t, Pos r ∧ Analytic r t ∧ Zero t ∧ Rep r t ∧ ∃ x, Graph t x ∧ New x := by
  obtain ⟨r, t, hr, ha, hz, hp, hfamily⟩ := seed
  have hb := bijective r t hr ha hp
  obtain ⟨x, hgraph, hold⟩ := hfamily hb
  exact ⟨r, t, hr, ha, hz, hp, x, hgraph, extend r t hr ha hz hp hb x hold⟩

set_option cleanup.letToHave false in
/-- Under directional integrability, the normalized analytic Hölder family
exhausts a fixed C² neighborhood of the reference link. The complementary
isomorphism supplies the uniform estimate that places each small competitor
in the neighborhood where the normalized graph is unique. -/
theorem exists_normalized_minimalLinkFamily_exhausting_c2
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {k : ℕ} (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hint : DegreeOneIntegrable A k) :
    ∃ (ε : ℝ) (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α),
      0 < ε ∧ AnalyticOnNhd ℝ M (ball 0 ε) ∧ M 0 = 0 ∧ RepresentsProjectedLinkCurvature C ε M ∧
      ∃ V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α),
        IsNormalizedProjectedGraph (E := ↥(linkDegreeOneSubspace A k))
          (S := ↥(linkNormalHolderHeightSpace C α)) (T := ↥(linkNormalHolderCurvatureSpace C α))
          (Y := ↥(holderCurvatureDegreeOneL C α k).ker)
          (holderHeightDegreeOneL C hα₁.le k) (linkDegreeOneHolderInclusion C hsphere k hα₁.le) M
          (holderCurvatureComplementL C hsphere hα₁.le k) V ∧
        ExhaustsC2SmallMinimalLinkGraphs C V := by
  let S := ↥(linkNormalHolderHeightSpace C α)
  let T := ↥(linkNormalHolderCurvatureSpace C α)
  let E := ↥(linkDegreeOneSubspace A k)
  let Bij (M : S → T) := Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα₁.le k M)
  let Graph (M : S → T) (V : E → S) := IsNormalizedProjectedGraph
    (E := E) (S := S) (T := T) (Y := ↥(holderCurvatureDegreeOneL C α k).ker)
    (holderHeightDegreeOneL C hα₁.le k) (linkDegreeOneHolderInclusion C hsphere k hα₁.le) M
    (holderCurvatureComplementL C hsphere hα₁.le k) V
  have seed := exists_normalized_geometric_minimalLinkFamily C hsphere hα₁.le hk hmin hα₀ hint
  have extend := extend_family_classification (T := S → T) (X := E → S)
    (Pos := fun ε => 0 < ε) (Analytic := fun ε M => AnalyticOnNhd ℝ M (ball 0 ε))
    (Zero := fun M => M 0 = 0) (Rep := RepresentsProjectedLinkCurvature C)
    (Bij := Bij)
    (Graph := Graph) (Old := LocallyParametrizesMinimalLinkGraphs C) (New := ExhaustsC2SmallMinimalLinkGraphs C)
  have bijective (ε : ℝ) (M : S → T) (hε : 0 < ε) (hM : AnalyticOnNhd ℝ M (ball 0 ε))
      (hGeo : RepresentsProjectedLinkCurvature C ε M) : Bij M :=
    (C.bijective_and_norm_le_holderComplementaryCurvatureDerivative
      hsphere k hk hα₀ hα₁ M hε (hM 0 (mem_ball_self hε)) hGeo).1
  apply extend seed bijective
  intro ε M hε hM hz hGeo hbij V hloc
  have bound := exists_c2MinimalLinkGraph_uniform_holder_estimate C hmin hsphere hα₀ hα₁ hk M hε
    (hM 0 (mem_ball_self hε)) hz hGeo hbij
  exact exhaustsC2_of_uniform_bound C V hloc bound

end Schauder.Analyticity
