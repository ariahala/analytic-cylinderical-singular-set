import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonFrozenAngularEmbedding
import Schauder.Analyticity.Deduction.SpineTraces.TheoremAFromSobolevSpineTraces

/-! # Theorem A from analyticity of the actual frozen Simon traces -/

namespace Schauder.Analyticity

open Set Metric

variable {d l k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Once the four traces of the frozen profiles are analytic, their exact
ray geometry and the local Theorem A conclusion follow. The fixed physical
family agrees with the normalized link chart near the zero label. -/
theorem NormalizedLinkChart.exists_excess_threshold_analyticCylindricalStratum_of_frozen_analyticTraces
    (chart : NormalizedLinkChart A k) (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : l + 3 ≤ s)
    (hk : k = l + 1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (hint : DegreeOneIntegrable A k) (K : ℝ) (hK : 0 < K)
    {U O₀ : Set ↥(linkDegreeOneSubspace A k)} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v) (hU : IsOpen U) (hU₀ : 0 ∈ U) (hv : v 0 = 0)
    (hO₀ : IsOpen O₀) (hzero : 0 ∈ O₀) (hdom₀ : O₀ ⊆ chart.domain)
    (hmatch : ∀ β : chart.domain, β.val ∈ O₀ → (chart.height β).val = v β.val)
    (H : ℝ) (hH : 0 ≤ H) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {σ τ ε r η : ℝ} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
        {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ}
        {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
        {χ : ball (0 : Vec n) τ → SmoothNormalSection A},
        SimonData chart M Φ b σ τ K ε bounds → 0 < σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
        (∀ y, IsFrozenSimonProfile chart hsphere Φ b v r η y.val (q y) (χ y)) →
        FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε) →
        ∀ {R : ℝ}, 0 < R → ∀ hRτ : R ≤ τ, AnalyticOnNhd ℝ Φ (ball 0 R) →
          ∀ (a : Vec n → Vec d) (β : Vec n → ↥(linkDegreeOneSubspace A k))
            (u : Vec n → SmoothNormalSection A),
            (∀ y (hy : y ∈ ball 0 R), let z : ball (0 : Vec n) τ := ⟨y, ball_subset_ball hRτ hy⟩
              a y = (q z).center ∧ β y = (q z).label ∧ u y = χ z) →
            AnalyticOnNhd ℝ a (ball 0 R) → AnalyticOnNhd ℝ β (ball 0 R) →
            AnalyticOnNhd ℝ (fun y => smoothLinkSobolev A hsphere s (u y)) (ball 0 R) →
            AnalyticCylindricalStratum chart M Φ b (min R (τ/64)) := by
  classical
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨O₁, ε₁, hO₁, h1, _, hε₁, hlocal⟩ :=
    chart.exists_excess_threshold_analyticCylindricalStratum_of_sobolevSpineTraces
      (n := n) C hsphere hs hk hl hcone hint K hK
  obtain ⟨ε₂, hε₂, hgeometry⟩ := exists_frozenProfiles_traceGeometry chart hsphere hgeom hU hU₀ hv
    (hO₀.inter hO₁) ⟨hzero,h1⟩ (inter_subset_left.trans hdom₀)
    (fun β hβ => hmatch β hβ.1) C H hH
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro σ τ ε r η M Φ b bounds q χ hSimon hσ hτ hτ₂ hε hsmall hprofile hfrozen R hR hRτ hΦ a β u hrep ha hβ hu
  have hdata := hgeometry hε (hsmall.trans (min_le_right _ _)) hprofile hfrozen
  choose b' hb' hb'mem hb'geometry using hdata
  let B (y : Vec n) : chart.domain :=
    if hy : y ∈ ball 0 R then b' ⟨y, ball_subset_ball hRτ hy⟩ else ⟨0, chart.zero_mem⟩
  have hB (y : Vec n) (hy : y ∈ ball 0 R) : B y = b' ⟨y, ball_subset_ball hRτ hy⟩ := by
    simp only [B, dite_eq_left hy]
  have hBanalytic : AnalyticOnNhd ℝ (fun y => (B y).val) (ball 0 R) := hβ.congr isOpen_ball (by
    intro y hy
    change β y = (B y).val
    rw [hB y hy, hb' _]
    exact (hrep y hy).2.1)
  let Ξ (y : Vec n) := horizontalLinkTrace chart (a y) (B y) (fun θ => ((u y).val θ).val)
  have hGeom (y : Vec n) (hy : y ∈ ball 0 R) :
      ((∀ ξ, Ξ y ξ ≠ 0) ∧ horizontalSliceCylinder (fderiv ℝ Φ y) (Ξ y) =
        centeredCylinder (fderiv ℝ Φ y) (chart.height (b y)).val) ∧
      RegularAngularLinkEmbedding A (fun ξ => NormedSpace.normalize (Ξ y ξ)) := by
    obtain ⟨ha', _, hu'⟩ := hrep y hy
    simpa only [Ξ, hB y hy, ha', hu'] using hb'geometry ⟨y, ball_subset_ball hRτ hy⟩
  exact hlocal hSimon hσ hτ hτ₂ hε (hsmall.trans (min_le_left _ _)) hR hΦ a B u
    (fun y hy => (hGeom y hy).1) (fun y hy => (hGeom y hy).2) ha hBanalytic
    (fun y hy => (hB y hy).symm ▸ (hb'mem ⟨y, ball_subset_ball hRτ hy⟩).2) hu

end Schauder.Analyticity
