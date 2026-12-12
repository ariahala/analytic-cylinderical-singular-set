import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessAnnularFamily
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalCharts

/-! # Chart smallness of the horizontal graph of a selected Simon annulus -/

namespace Schauder.Analyticity

open Metric Set

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Fixing the annular chart cover, any prescribed chart tolerance holds on
the exact horizontalization of each selected aligned graph. The threshold is
chosen before the surface, spine point, scale and graph. -/
theorem SimonLinkFamilyAgreement.exists_horizontalChartSmall_threshold_for_annularGraph
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ ε₀ > 0, ∀ {σ τ ε : ℝ} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
      {b : Vec n → chart.domain} {U : Set ↥(linkDegreeOneSubspace A k)}
      {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ},
      0 ≤ σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
      SimonLinkFamilyAgreement chart U v b τ → ∀ c : SimonAnnularCenter n τ,
      ∀ raw : SimonAnnularGraph chart M Φ b bounds ε σ c.val, ∀ i : Fin (annularChartCover A).count,
        UnitAnnulusHorizontalChartSmall A ((annularChartCover A).index i)
          (witnessHorizontalDomain (n := n) (annularChartCover A) i) raw.horizontal s := by
  obtain ⟨ε₀,hε₀,hData⟩ :=
    SimonLinkFamilyAgreement.exists_horizontalErrorThreshold chart n hsphere K hK bounds hs
  refine ⟨ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b U v hσ hτ hτ₁ hε hSmall hSimon hAgree c raw i
  have hDouble := ball_subset_ball (by linarith only [hτ] : τ ≤ 2*τ) c.property.2
  have hEq := hAgree.height_eq c.val.2 hDouble
  have hGraph := raw.annulus
  dsimp only at hGraph
  rw [hEq] at hGraph
  obtain ⟨hError,_,_,_⟩ := hData σ τ ε M Φ b U v hσ hτ hτ₁ hε hSmall hSimon hAgree
    c.val.2 c.property.2 c.val.1 c.property.1.1 c.property.1.2 raw.domain raw.height hGraph
  let a := min (1/2 : ℝ) (s/2)
  have ha : 0 ≤ a := le_min (by norm_num) (by positivity)
  have ha₂ : a ≤ 1/2 := min_le_left _ _
  have hδ : 2*a ≤ s := by linarith only [show a ≤ s/2 from min_le_right _ _]
  simpa only [SimonAnnularGraph.horizontal,hEq] using
    (witnessHorizontalHeight_chartSmall hError ha ha₂ i).mono hδ

end Schauder.Analyticity
