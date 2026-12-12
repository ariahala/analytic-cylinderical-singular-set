import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderAnalyticity
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphAllSpatialOrders
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyMovingComplementaryRegularity
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyRegularityNeighborhood

/-! # The normalized minimal-link family in every higher Hölder norm -/

namespace Schauder.Analyticity

open Filter Set Metric
open scoped NNReal ContDiff Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

attribute [local irreducible] holderHeightDegreeOneL holderCurvatureDegreeOneL
  holderCurvatureComplementL linkDegreeOneHolderInclusion

private theorem norm_lt_of_mem_ball_zero {E : Type*} [NormedAddCommGroup E] {w : E} {r : ℝ}
    (h : w ∈ ball (0 : E) r) : ‖w‖ < r := mem_ball_zero_iff.mp h

set_option cleanup.letToHave false in
set_option maxHeartbeats 7500000 in
/-- One parameter ball gives the normalized smooth family, geometric
exhaustion in a fixed C² neighborhood, and analyticity in every higher
Hölder space. The same ball has the projection gap used for polar transport. -/
theorem exists_normalized_minimalLinkFamily_analytic_higher
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα : 0 < α) (hα₁ : α < 1)
    (hint : DegreeOneIntegrable A k) :
    ∃ (V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α))
      (ρ : ℝ) (K : Fin A.count → Set (Vec l)) (η : ℝ), 0 < ρ ∧ 0 < η ∧
      V 0 = 0 ∧ HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα₁.le) 0 ∧
      (∀ b, holderHeightDegreeOneL C hα₁.le k (V b) = b) ∧
      (∀ b ∈ ball 0 ρ,
        let v := holderHeightSection C (V b)
        isC2MinimalLinkGraph A v ∧
        (∀ i, ContDiffOn ℝ ∞ (fun q => (v (A.param i q)).val) (A.param i).source ∧
          ContDiffOn ℝ ∞ (fun q => (linkNormalGraphChart A v i q).val) (A.param i).source) ∧
        (∀ θ : Γ, ‖(sphericalNormalFiber Γ θ).starProjection - (sphericalNormalFiber
          (range (linkDirection v)) (linkNormalGraphPoint v θ)).starProjection‖ < 1)) ∧
      (∀ n : ℕ, ∃ V' : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalChartHolderSpace C (2 + n) α),
        AnalyticOnNhd ℝ V' (ball 0 ρ) ∧ ∀ b ∈ ball 0 ρ,
          linkHigherHolderHeightInclusionL C hα₁.le n (V' b) = V b) ∧
      (∀ i, IsCompact (K i) ∧ K i ⊆ (A.param i).source) ∧
      (∀ θ : Γ, ∃ i, θ ∈ (A.param i) '' interior (K i)) ∧
      ∀ v : NormalSection Γ, isC2MinimalLinkGraph A v →
        (∀ (i : Fin A.count) (m : ℕ), m ≤ 2 → ∀ p ∈ K i,
          ‖iteratedFDeriv ℝ m (fun q => (v (A.param i q)).val) p‖ < η) →
        ∃! b : ball (0 : ↥(linkDegreeOneSubspace A k)) ρ, holderHeightSection C (V b.val) = v := by
  obtain ⟨ε, M, hε, hM, hM0, hGeo, V, hNorm, ρ₀, K₀, η₀, hρ₀, hη₀,
    hA, hFamily, hK₀, hCover₀, hClass₀⟩ :=
    exists_normalized_minimalLinkFamily_with_complementary_isomorphisms C hsphere hk hmin hα hα₁ hint
  have hExhaust : ExhaustsC2SmallMinimalLinkGraphs C V :=
    ⟨ρ₀, K₀, η₀, hρ₀, hη₀, hA, fun b hb => (hFamily b hb).1, hK₀, hCover₀, hClass₀⟩
  have hM₀A : AnalyticAt ℝ M 0 := hM 0 (mem_ball_self hε)
  have hBij : Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα₁.le k M) :=
    (C.bijective_and_norm_le_holderComplementaryCurvatureDerivative
      hsphere k hk hα hα₁ M hε hM₀A hGeo).1
  have hBound := exists_c2MinimalLinkGraph_uniform_holder_estimate C hmin hsphere hα hα₁
    hk M hε hM₀A hM0 hGeo hBij
  obtain ⟨rS, hrS, hSmooth⟩ := exists_holderHeightSection_contDiffOn_infty (α := α) C hmin
  obtain ⟨rR, hrR, hHigherReg⟩ := C.exists_holderHeight_complementary_derivative_has_high_regularity hmin hα hα₁
  obtain ⟨rG, hrG, hGap⟩ := C.exists_normalProjectionGap_on_chart_cover (α := α) hsphere
  obtain ⟨rH, hrH, hHigher⟩ :=
    analyticOnNhd_higherHolderHeight_of_solution_regular (k := k) C hsphere hα₁.le hε M hM hGeo
  let r := min rS (min rR (min rG rH))
  have hr : 0 < r := lt_min hrS (lt_min hrR (lt_min hrG hrH))
  let Good (b : ↥(linkDegreeOneSubspace A k)) :=
    b ∈ ball 0 ρ₀ ∧ ‖V b‖ < r
  have ht : Tendsto V (𝓝 0) (𝓝 0) := by
    rw [← hNorm.zero]
    exact hNorm.analyticAt.continuousAt
  have hHeightNear : ∀ᶠ b in 𝓝 (0 : ↥(linkDegreeOneSubspace A k)),
      V b ∈ ball (0 : linkNormalHolderHeightSpace C α) r :=
    ht.eventually_mem (ball_mem_nhds (0 : linkNormalHolderHeightSpace C α) hr)
  have hParamNear : ∀ᶠ b in 𝓝 (0 : ↥(linkDegreeOneSubspace A k)), b ∈ ball 0 ρ₀ :=
    ball_mem_nhds 0 hρ₀
  have hGood : ∀ᶠ b in 𝓝 0, Good b := by
    filter_upwards [hParamNear, hHeightNear] with b hb hv
    exact ⟨hb, @norm_lt_of_mem_ball_zero ↥(linkNormalHolderHeightSpace C α) (Submodule.normedAddCommGroup _)
      (V b) r hv⟩
  obtain ⟨ρ, K, η, hρ, hη, _, hNew, hK, hCover, hClass⟩ :=
    hExhaust.exists_ball_with_property C (holderHeightDegreeOneL C hα₁.le k) hNorm.parameter hBound hGood
  have hOld (b : ↥(linkDegreeOneSubspace A k)) (hb : b ∈ ball 0 ρ) :=
    hFamily b (hNew b hb).2.1
  have hSm (b : ↥(linkDegreeOneSubspace A k)) (hb : b ∈ ball 0 ρ) :=
    hSmooth (V b) ((hNew b hb).2.2.trans_le (min_le_left _ _)) (hNew b hb).1
  have hSize (b : ↥(linkDegreeOneSubspace A k)) (hb : b ∈ ball 0 ρ) :
      V b ∈ ball 0 ε ∧ ‖V b‖ < rH ∧ isC2MinimalLinkGraph A (holderHeightSection C (V b)) :=
    ⟨(hOld b hb).2.1, (hNew b hb).2.2.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))), (hNew b hb).1⟩
  have hReg (n : ℕ) (b : ↥(linkDegreeOneSubspace A k)) (hb : b ∈ ball 0 ρ)
      (w : (holderHeightDegreeOneL C hα₁.le k).ker) (f : (higherHolderCurvatureDegreeOneL C hα₁.le k n).ker)
      (hf : holderComplementaryCurvatureDerivativeAt C hsphere hα₁.le k M (V b) w =
        higherHolderCurvatureComplementInclusionL C hα₁.le k n f) :
      ∃ W, linkHigherHolderHeightInclusionL C hα₁.le n W = w.val := by
    have hRsmall : ‖V b‖ < rR :=
      (hNew b hb).2.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hMdiff : DifferentiableAt ℝ M (V b) := (hM (V b) (hOld b hb).2.1).differentiableAt
    have hf' : (holderComplementaryCurvatureDerivativeAt C hsphere hα₁.le k M (V b) w).val =
        linkNormalChartHolderToCurvatureL C hα₁.le n f.val := by
      change _ = (higherHolderCurvatureComplementInclusionL C hα₁.le k n f).val
      exact congrArg (fun z : (holderCurvatureDegreeOneL C α k).ker => z.val) hf
    exact hHigherReg (V b) hRsmall (hNew b hb).1 (fun i => (hSm b hb i).1)
      M (ε := ε) hGeo (hOld b hb).2.1 hMdiff k n w f.val hf'
  have hAnalytic : ∀ n : ℕ,
      ∃ V' : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalChartHolderSpace C (2 + n) α),
        AnalyticOnNhd ℝ V' (ball 0 ρ) ∧ ∀ b ∈ ball 0 ρ,
          linkHigherHolderHeightInclusionL C hα₁.le n (V' b) = V b := by
    exact hHigher V (U := ball (0 : ↥(linkDegreeOneSubspace A k)) ρ)
      isOpen_ball (fun b _ => hNorm.parameter b) hSize
      (fun b hb i m => (contDiffOn_infty.mp (hSm b hb i).1) m)
      (fun b hb => (hOld b hb).2.2.2.1)
      (fun b hb => ((hOld b hb).2.2.2.2).mono fun _ h => h.mp)
      (fun b hb => (hOld b hb).2.2.1) hReg
  refine ⟨V, ρ, K, η, hρ, hη, hNorm.zero, hNorm.derivative, hNorm.parameter, ?_,
    hAnalytic, hK, hCover, hClass⟩
  intro b hb
  have hGsmall : ‖V b‖ < rG :=
    (hNew b hb).2.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  exact ⟨(hNew b hb).1, hSm b hb, hGap (V b).val hGsmall (holderHeightSection C (V b))
    (holderHeightSection_apply C (V b))⟩

end Schauder.Analyticity
