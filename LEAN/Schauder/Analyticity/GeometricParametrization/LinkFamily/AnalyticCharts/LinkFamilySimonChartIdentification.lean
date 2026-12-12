import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyAnalyticMinimalLinks
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySimonChartNeighborhood
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkParameterUniqueness

/-! # Identification of normalized link charts with the analytic family -/

namespace Schauder.Analyticity

open Set Metric
open scoped NNReal ContDiff Topology

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- A normalized chart agrees near zero with every normalized family exhausting
the small minimal graphs. Equality of physical heights fixes the parameter by
uniqueness of the angular projection. -/
theorem NormalizedLinkChart.exists_open_height_eq_of_exhaustion
    (chart : NormalizedLinkChart A k) {U : Set ↥(linkDegreeOneSubspace A k)}
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hParam : ∀ b ∈ U, ∃ w : SmoothNormalSection A,
      w.val = v b ∧ normalizedLinkParameter A k w b)
    (K : Fin A.count → Set (Vec l))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (A.param i).source) {η : ℝ} (hη : 0 < η)
    (hExhaust : ∀ w : NormalSection Γ, isC2MinimalLinkGraph A w →
      (∀ (i : Fin A.count) (j : ℕ), j ≤ 2 → ∀ p ∈ K i,
        ‖iteratedFDeriv ℝ j (fun q => (w (A.param i q)).val) p‖ < η) →
      ∃! b : U, v b.val = w) :
    ∃ O : Set ↥(linkDegreeOneSubspace A k), IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧
      O ⊆ U ∧ ∀ b : chart.domain, b.val ∈ O → (chart.height b).val = v b.val := by
  obtain ⟨r, hr, hdom, hsmall⟩ := chart.exists_ball_height_iteratedFDeriv_lt K hK hη
  have hmatch (b : chart.domain) (hb : b.val ∈ ball 0 r) :
      b.val ∈ U ∧ (chart.height b).val = v b.val := by
    obtain ⟨c, hc, _⟩ := hExhaust (chart.height b).val
      (isC2MinimalLinkGraph_of_isMinimalLinkGraph A _ (chart.minimal b)) (hsmall b hb)
    obtain ⟨w, hw, hwParam⟩ := hParam c.val c.property
    have heq : w = chart.height b := Subtype.ext (hw.trans hc)
    have hcb : c.val = b.val := normalizedLinkParameter_unique (chart.height b) _ _
      (heq ▸ hwParam) (chart.parameter b)
    exact ⟨hcb ▸ c.property, hcb ▸ hc.symm⟩
  exact ⟨ball 0 r, isOpen_ball, mem_ball_self hr, hdom,
    fun b hb => (hmatch ⟨b, hdom hb⟩ hb).1, fun b hb => (hmatch b hb).2⟩

set_option cleanup.letToHave false in
set_option maxHeartbeats 1400000 in
/-- The family of Lemma 3.1 has a single parameter ball for every higher
Hölder order. Each normalized link chart agrees with this same family at its
own parameter on a neighborhood of the origin. -/
theorem exists_analytic_minimalLinkFamily_identifying_normalizedCharts
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα : 0 < α) (hα₁ : α < 1)
    (hint : DegreeOneIntegrable A k) :
    let E := ↥(linkDegreeOneSubspace A k)
    ∃ (V : E → linkNormalHolderHeightSpace C α) (ρ : ℝ),
    let U : Set E := ball 0 ρ
    let v := fun b => holderHeightSection C (V b)
    0 < ρ ∧ v 0 = 0 ∧
    HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα₁.le) 0 ∧
    (∀ b ∈ U, holderHeightDegreeOneL C hα₁.le k (V b) = b ∧ isC2MinimalLinkGraph A (v b)) ∧
    (∀ n : ℕ, ∃ W : E → linkNormalChartHolderSpace C (2 + n) α,
      AnalyticOnNhd ℝ W U ∧ ∀ b ∈ U, linkHigherHolderHeightInclusionL C hα₁.le n (W b) = V b) ∧
    (∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (fun z : E × Vec l => (linkNormalGraphChart A (v z.1) i z.2).val)
        (U ×ˢ (A.param i).source) ∧
      ContDiffOn ℝ ∞ (fun z : E × Vec l => linkPolarNormalTransportAt (v z.1) (A.param i z.2))
        (U ×ˢ (A.param i).source)) ∧
    ∀ chart : NormalizedLinkChart A k, ∃ O : Set E, IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧
      O ⊆ U ∧ ∀ b : chart.domain, b.val ∈ O → (chart.height b).val = v b.val := by
  obtain ⟨V, ρ, K, η, hρ, hη, hzero, hderiv, hfamily, hK, _, hExhaust, hHigher, _,
    hJoint, _⟩ := exists_analytic_minimalLinkFamily C hsphere hk hmin hα hα₁ hint
  exact ⟨V, ρ, hρ, hzero, hderiv, fun b hb => ⟨(hfamily b hb).1, (hfamily b hb).2.1⟩,
    hHigher, hJoint, fun chart => chart.exists_open_height_eq_of_exhaustion _
      (fun b hb => (hfamily b hb).2.2.1) K hK hη hExhaust⟩

end Schauder.Analyticity
