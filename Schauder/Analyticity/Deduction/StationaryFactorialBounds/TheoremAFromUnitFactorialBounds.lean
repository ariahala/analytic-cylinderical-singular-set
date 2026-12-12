import Schauder.Analyticity.Deduction.SpineTraces.SimonUnitAnalyticTracesFromFactorials
import Schauder.Analyticity.Deduction.SpineTraces.TheoremAFromUnitAnalyticTraces

/-! # The local Theorem A conclusion from the unit-slice factorial bounds -/

namespace Schauder.Analyticity

open Set Metric
open scoped NNReal

variable {d l k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The factorial bound on the actual unit fields gives the local analytic
cylindrical stratum for the frozen tangent profiles. All radii are returned
in the physical coordinates of the original varifold. -/
theorem NormalizedLinkChart.exists_excess_threshold_analyticCylindricalStratum_of_unit_factorialBounds
    (chart : NormalizedLinkChart A k) (cover : AnnularChartCover A)
    (hsphere : ∀ ξ : Γ, ‖ξ.val‖ = 1) (hs : 2 ≤ s) (hsl : l + 3 ≤ s + 2)
    (hk : k = l + 1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (hint : DegreeOneIntegrable A k) (K : ℝ) (hK : 0 < K)
    {U O : Set ↥(linkDegreeOneSubspace A k)} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v) (hU : IsOpen U) (hU₀ : 0 ∈ U) (hv : v 0 = 0)
    (hO : IsOpen O) (hO₀ : 0 ∈ O) (hdom : O ⊆ chart.domain)
    (hmatch : ∀ β : chart.domain, β.val ∈ O → (chart.height β).val = v β.val)
    (H : ℝ) (hH : 0 ≤ H) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {σ τ ε r η C₀ : ℝ} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
        {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ} {Cs : ℕ → ℝ}
        {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
        {χ : ball (0 : Vec n) τ → SmoothNormalSection A},
        SimonData chart M Φ b σ τ K ε bounds → 0 < σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
        (∀ y, IsFrozenSimonProfile chart hsphere Φ b v r η y.val (q y) (χ y)) →
        (∀ y θ, ((χ y).val θ).val = (q y).normal θ) →
        FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε) →
        ∀ (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε r C₀ Cs q) {R C L : ℝ} {α : ℝ≥0},
          0 < R → R ≤ 1 → 0 < α → α ≤ 1 → 0 ≤ C → 1 ≤ L →
          P.HasSpineTraces χ → P.HasUnitFactorialMixedBound s α R C L →
          AnalyticCylindricalStratum chart M Φ b (min ((τ/16)*R) (τ/64)) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨ε₀, hε₀, hlocal⟩ :=
    chart.exists_excess_threshold_analyticCylindricalStratum_of_unit_analyticTraces cover hsphere hsl
      hk hl hcone hint K hK hgeom hU hU₀ hv hO hO₀ hdom hmatch H hH
  refine ⟨ε₀, hε₀, ?_⟩
  intro σ τ ε r η C₀ M Φ b bounds Cs q χ hSimon hσ hτ hτ₂ hε hsmall hprofile hχ hfrozen
    P R C L α hR hR₁ hα hα₁ hC hL hTrace hMixed
  obtain ⟨hΦ, ha, hβ, hu⟩ :=
    P.unitAnalyticTraces_of_factorial_canonicalHessian hτ hs hTrace hχ hR hR₁ hα hα₁ hC hL hMixed
  exact hlocal hSimon hσ hτ hτ₂ hε hsmall hprofile hfrozen P hR hR₁ hΦ ha hβ hu

end Schauder.Analyticity
