import Schauder.Analyticity.Deduction.SpineTraces.SimonSobolevAnalyticAngularJets
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.TheoremAFromAnalyticParameters

/-! # The local Theorem A conclusion from Sobolev-valued spine traces -/

namespace Schauder.Analyticity

open Set Metric

variable {d l k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The high-mode trace can be taken in its angular Sobolev norm. The
uniform first angular jets required by the cylinder decoder follow from
that analytic trace and its smooth representatives. -/
theorem NormalizedLinkChart.exists_excess_threshold_analyticCylindricalStratum_of_sobolevSpineTraces
    (chart : NormalizedLinkChart A k) (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : l + 3 ≤ s)
    (hk : k = l + 1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (hint : DegreeOneIntegrable A k) (K : ℝ) (hK : 0 < K) :
    ∃ (O : Set ↥(linkDegreeOneSubspace A k)) (ε₀ : ℝ),
      IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧ 0 < ε₀ ∧
      ∀ {σ τS ε : ℝ} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
        {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ},
        SimonData chart M Φ b σ τS K ε bounds → 0 < σ → 0 < τS → 2*τS ≤ 1 →
        0 ≤ ε → ε ≤ ε₀ → ∀ {R : ℝ}, 0 < R → AnalyticOnNhd ℝ Φ (ball 0 R) →
          ∀ (a : Vec n → Vec d) (β : Vec n → chart.domain) (u : Vec n → SmoothNormalSection A),
            let χ (y : Vec n) (θ : Γ) := ((u y).val θ).val
            let Ξ := fun y => horizontalLinkTrace chart (a y) (β y) (χ y)
            let L := fun y => fderiv ℝ Φ y
            (∀ y ∈ ball 0 R, (∀ ξ, Ξ y ξ ≠ 0) ∧ horizontalSliceCylinder (L y) (Ξ y) =
              centeredCylinder (L y) (chart.height (b y)).val) →
            (∀ y ∈ ball 0 R, RegularAngularLinkEmbedding A (fun ξ => NormedSpace.normalize (Ξ y ξ))) →
            AnalyticOnNhd ℝ a (ball 0 R) → AnalyticOnNhd ℝ (fun y => (β y).val) (ball 0 R) →
            (∀ y ∈ ball 0 R, (β y).val ∈ O) →
            AnalyticOnNhd ℝ (fun y => smoothLinkSobolev A hsphere s (u y)) (ball 0 R) →
            AnalyticCylindricalStratum chart M Φ b (min R (τS/64)) := by
  obtain ⟨O, ε₀, hO, hO₀, hdom, hε₀, hsolve⟩ :=
    chart.exists_excess_threshold_analyticCylindricalStratum_of_spineTraces (n := n) C hk hl hcone hint K hK
  refine ⟨O, ε₀, hO, hO₀, hdom, hε₀, ?_⟩
  intro σ τS ε M Φ b bounds hSimon hσ hτ hτ₂ hε hsmall R hR hΦ a β u χ Ξ L hgeom hreg ha hβ hβO hu
  refine hsolve hSimon hσ hτ hτ₂ hε hsmall hR hΦ a β χ hgeom hreg ha hβ hβO ?_ ?_
  · intro y _ j p
    have hsub : C.curvatureChartCore j ⊆ (A.param (C.index j)).source := by
      apply (closedBall_subset_closedBall ?_).trans (C.good j).2
      linarith only [(C.good j).1]
    exact (((u y).property (C.index j) 1).contDiffAt
      ((A.param (C.index j)).open_source.mem_nhds (hsub p.property))).differentiableAt (by simp)
  · exact C.analyticAngularFirstJetsOn_of_sobolev_trace hsphere hs hu

end Schauder.Analyticity
