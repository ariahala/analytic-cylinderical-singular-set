import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonRestrictedSliceSupport
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonStratumTangentDirections
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonTiltedTraceCoordinates

/-! # The local Theorem A conclusion from analytic spine data -/

namespace Schauder.Analyticity

open Set Metric

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Analyticity of the original Simon graph and label on any positive spine ball
gives the local conclusion of Theorem A on the portion of the ball allowed by
nearest-stratum regularity. One excess threshold works for every Simon witness. -/
theorem NormalizedLinkChart.exists_excess_threshold_analyticCylindricalStratum
    (chart : NormalizedLinkChart A k) (hk : k = l + 1) (hl : 0 < l)
    (hcone : is_minimal_cone_link A) (K : ℝ) (hK : 0 < K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {σ τS ε : ℝ} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
        {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ},
        SimonData chart M Φ b σ τS K ε bounds → 0 < σ → 0 < τS → τS ≤ 1 →
        0 ≤ ε → ε ≤ ε₀ → ∀ {R : ℝ}, 0 < R → AnalyticOnNhd ℝ Φ (ball 0 R) →
          AnalyticOnNhd ℝ (fun y => (b y).val) (ball 0 R) →
          AnalyticCylindricalStratum chart M Φ b (min R (τS/64)) := by
  have hsphere (ξ : Γ) : ‖ξ.val‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using hcone.1.2.1 ξ.property
  obtain ⟨ε₀, hε₀, hsingular⟩ :=
    chart.exists_excess_threshold_stratum_singular (n := n) hsphere hk hl hcone K hK
  refine ⟨ε₀, hε₀, ?_⟩
  intro σ τS ε M Φ b bounds h hσ hτS hτS₁ hε hsmall R hR hΦ hb
  let ρ := min R (τS/64)
  have hρ : 0 < ρ := lt_min hR (div_pos hτS (by norm_num))
  have hρS : ρ ≤ τS/64 := min_le_right _ _
  have hρR : ball (0 : Vec n) ρ ⊆ ball 0 R := ball_subset_ball (min_le_left _ _)
  apply h.analyticCylindricalStratum_of_singular_graph hρ hρS (hΦ.mono hρR) (hb.mono hρR)
  intro y hy
  apply hsingular h hσ hτS₁ hε hsmall
  exact ball_subset_ball (by linarith only [hρS,hτS] : ρ/2 ≤ τS) hy.2

/-- The four analytic spine traces give the same conclusion when their
horizontal rays are a regular parametrization of the original tangent
cylinder. The angular trace assumptions are those of the four-trace decoder. -/
theorem NormalizedLinkChart.exists_excess_threshold_analyticCylindricalStratum_of_spineTraces
    (chart : NormalizedLinkChart A k) (C : AnnularChartCover A)
    (hk : k = l + 1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (hint : DegreeOneIntegrable A k) (K : ℝ) (hK : 0 < K) :
    ∃ (O : Set ↥(linkDegreeOneSubspace A k)) (ε₀ : ℝ),
      IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧ 0 < ε₀ ∧
      ∀ {σ τS ε : ℝ} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
        {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ},
        SimonData chart M Φ b σ τS K ε bounds → 0 < σ → 0 < τS → 2*τS ≤ 1 →
        0 ≤ ε → ε ≤ ε₀ → ∀ {R : ℝ}, 0 < R → AnalyticOnNhd ℝ Φ (ball 0 R) →
          ∀ (a : Vec n → Vec d) (β : Vec n → chart.domain) (χ : Vec n → Γ → Vec d),
            let Ξ := fun y => horizontalLinkTrace chart (a y) (β y) (χ y)
            let L := fun y => fderiv ℝ Φ y
            (∀ y ∈ ball 0 R, (∀ ξ, Ξ y ξ ≠ 0) ∧ horizontalSliceCylinder (L y) (Ξ y) =
              centeredCylinder (L y) (chart.height (b y)).val) →
            (∀ y ∈ ball 0 R, RegularAngularLinkEmbedding A (fun ξ => NormedSpace.normalize (Ξ y ξ))) →
            AnalyticOnNhd ℝ a (ball 0 R) → AnalyticOnNhd ℝ (fun y => (β y).val) (ball 0 R) →
            (∀ y ∈ ball 0 R, (β y).val ∈ O) →
            (∀ y ∈ ball 0 R, ∀ j (q : C.curvatureChartCore j),
              DifferentiableAt ℝ (fun p => χ y (A.param (C.index j) p)) q) →
            AnalyticAngularFirstJetsOn C χ (ball 0 R) →
            AnalyticCylindricalStratum chart M Φ b (min R (τS/64)) := by
  have hsphere (ξ : Γ) : ‖ξ.val‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using hcone.1.2.1 ξ.property
  obtain ⟨O, ε₁, hO, hO₀, hdom, hε₁, htrace⟩ :=
    chart.analyticOnNhd_tangentCoordinates_from_spineTraces C n hsphere hk hcone.1 hint K hK
  obtain ⟨ε₂, hε₂, hlocal⟩ :=
    chart.exists_excess_threshold_analyticCylindricalStratum (n := n) hk hl hcone K hK
  refine ⟨O, min ε₁ ε₂, hO, hO₀, hdom, lt_min hε₁ hε₂, ?_⟩
  intro σ τS ε M Φ b bounds h hσ hτS hτS₂ hε hsmall R hR hΦ a β χ Ξ L hgeom hreg ha hβ hβO hdiff hjets
  let ρ := min R (τS/64)
  have hρ : 0 < ρ := lt_min hR (div_pos hτS (by norm_num))
  have hρS : ρ ≤ τS/64 := min_le_right _ _
  have hρR : ball (0 : Vec n) ρ ⊆ ball 0 R := ball_subset_ball (min_le_left _ _)
  have hρ₂ : ball (0 : Vec n) ρ ⊆ ball 0 (2*τS) :=
    ball_subset_ball (by linarith only [hρS,hτS])
  have hpair := htrace σ τS ε bounds M Φ b hσ.le hτS hτS₂ hε (hsmall.trans (min_le_left _ _)) h
    (ball 0 ρ) isOpen_ball hρ₂ (hΦ.mono hρR) a β χ
    (fun y hy => hgeom y (hρR hy)) (fun y hy => hreg y (hρR hy))
    (ha.mono hρR) (hβ.mono hρR) (fun y hy => hβO y (hρR hy))
    (fun y hy => hdiff y (hρR hy)) (by
      obtain ⟨Y, T, hY, hT, hrep⟩ := hjets
      exact ⟨Y,T,fun j => (hY j).mono hρR,fun j i => (hT j i).mono hρR,fun y hy => hrep y (hρR hy)⟩)
  have hb : AnalyticOnNhd ℝ (fun y => (b y).val) (ball 0 ρ) := fun y hy =>
    analyticAt_snd.comp (hpair y hy)
  have hconclusion := hlocal h hσ hτS (by linarith only [hτS₂,hτS]) hε
    (hsmall.trans (min_le_right _ _)) hρ (hΦ.mono hρR) hb
  rwa [min_eq_left hρS] at hconclusion

end Schauder.Analyticity
