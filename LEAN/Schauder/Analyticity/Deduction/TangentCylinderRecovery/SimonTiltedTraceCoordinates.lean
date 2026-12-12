import Schauder.Analyticity.Deduction.SpineTraces.SimonHorizontalTraceFormation
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonTiltedLabelAnalytic
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonTiltedTraceAnalyticJets
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonHorizontalStraighteningEmbedding

/-! # The original tangent-cylinder coordinates from horizontal traces -/

namespace Schauder.Analyticity

open Set Metric
open scoped BoundedContinuousFunction Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Straightening and radial normalization preserve the uniform analytic first
jets and the regular embedding of the observed horizontal ray directions. -/
theorem regularAnalyticLinkTraceOn_straightenedHorizontalDirection (C : AnnularChartCover A)
    {L : Vec n → Vec n →L[ℝ] Vec d} {Ξ : Vec n → Γ → Vec d} {S : Set (Vec n)}
    (hS : IsOpen S) (hL : AnalyticOnNhd ℝ L S)
    (hM : ∀ z ∈ S, AnalyticAt ℝ
      (fun M : Vec n →L[ℝ] Vec d => (horizontalStraighteningMap M).toContinuousLinearMap) (L z))
    (hne : ∀ z ∈ S, ∀ θ, Ξ z θ ≠ 0)
    (hreg : ∀ z ∈ S, RegularAngularLinkEmbedding A (fun θ => NormedSpace.normalize (Ξ z θ)))
    (hdiff : ∀ z ∈ S, ∀ j (q : C.curvatureChartCore j),
      DifferentiableAt ℝ (fun p => Ξ z (A.param (C.index j) p)) q)
    (hjets : AnalyticAngularFirstJetsOn C Ξ S) :
    RegularAnalyticLinkTraceOn C (fun z => straightenedHorizontalDirection (L z) (Ξ z)) S := by
  obtain ⟨Y, T, hY, hT, hrep⟩ := hjets
  refine ⟨fun z hz => straightenedHorizontalDirection_regularEmbedding A (L z) (Ξ z) (hne z hz)
    (hreg z hz).1 (hreg z hz).2.1 (hreg z hz).2.2, ?_⟩
  have h (j : Fin C.count) := exists_analyticOnNhd_straightenedHorizontalDirection_jets
    (K := C.curvatureChartCore j) (isCompact_closedBall _ _) (A.param (C.index j)) L Ξ
    hS hL hM (Y j) (T j) (hY j) (hT j) (fun z hz q => hrep z hz j q)
    (fun z hz q => ⟨hne z hz _, hdiff z hz j q⟩)
  choose W D hW hD hWD using h
  exact ⟨W, D, hW, hD, fun z hz j q => hWD j z hz q⟩

/-- Real analyticity of the original pair of tangent-cylinder coordinates
from the unstraightened horizontal trace. The threshold controls the label
inverse and the tilt simultaneously, before choosing the Simon witness. -/
theorem NormalizedLinkChart.analyticOnNhd_tangentCoordinates_from_horizontalTrace
    (chart : NormalizedLinkChart A k) (C : AnnularChartCover A) (n : ℕ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k) (K : ℝ) (hK : 0 < K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (σ τ ε : ℝ) (bound : ℕ → ℝ → ℝ)
      (M : VarifoldMeasure (d + n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
      0 ≤ σ → 0 < τ → 2 * τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
      ∀ (S : Set (Vec n)), IsOpen S → S ⊆ ball 0 (2 * τ) → AnalyticOnNhd ℝ Φ S →
      ∀ (a : Vec n → Vec d) (β : Vec n → chart.domain) (χ : Vec n → Γ → Vec d),
        let Ξ := fun y => horizontalLinkTrace chart (a y) (β y) (χ y)
        let L := fun y => fderiv ℝ Φ y
        (∀ y ∈ S, (∀ θ, Ξ y θ ≠ 0) ∧ horizontalSliceCylinder (L y) (Ξ y) =
          centeredCylinder (L y) (chart.height (b y)).val) →
        (∀ y ∈ S, RegularAngularLinkEmbedding A (fun θ => NormedSpace.normalize (Ξ y θ))) →
        (∀ y ∈ S, ∀ j (q : C.curvatureChartCore j),
          DifferentiableAt ℝ (fun p => Ξ y (A.param (C.index j) p)) q) →
        AnalyticAngularFirstJetsOn C Ξ S →
        AnalyticOnNhd ℝ (fun y => (L y, (b y).val)) S := by
  obtain ⟨r, hr, hmat⟩ := exists_pos_analyticOnNhd_horizontalStraighteningMap d n
  obtain ⟨δ, hδ, hb⟩ := chart.analyticOnNhd_simonLabel_from_tiltedTrace C hs hk hmin hint K hK
  refine ⟨min δ (r / (2 * K)), lt_min hδ (by positivity), ?_⟩
  intro σ τ ε bound M Φ b hσ hτ hτ₁ hε hε' hSimon S hS hsub hΦ a β χ Ξ L hgeom hreg hdiff hjets
  have hL : AnalyticOnNhd ℝ L S := fun y hy => (hΦ y hy).fderiv
  have hsmall (y : Vec n) (hy : y ∈ S) : L y ∈ ball 0 r := by
    have hscale := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp (hε'.trans (min_le_right _ _))
    apply mem_ball_zero_iff.mpr
    exact (hSimon.tilt_bound y (hsub hy)).trans_lt (by linarith only [hscale, hr])
  have htrace := regularAnalyticLinkTraceOn_straightenedHorizontalDirection C hS hL
    (fun y hy => hmat _ (hsmall y hy)) (fun y hy => (hgeom y hy).1) hreg hdiff hjets
  have hlabel := hb n σ τ ε bound M Φ b hσ hτ hτ₁ hε (hε'.trans (min_le_left _ _))
    hSimon S hS hsub a β χ hgeom htrace
  exact fun y hy => (hL y hy).prod (hlabel y hy)

/-- The four analytic spine traces determine the original tilt and Simon
label jointly. The slice contributes its reconstructed tangent cylinder
and regular embedded angular rays. The trace of the normal residual enters
only through its uniform position and first angular derivatives. -/
theorem NormalizedLinkChart.analyticOnNhd_tangentCoordinates_from_spineTraces
    (chart : NormalizedLinkChart A k) (C : AnnularChartCover A) (n : ℕ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k) (K : ℝ) (hK : 0 < K) :
    ∃ (O : Set ↥(linkDegreeOneSubspace A k)) (ε₀ : ℝ),
      IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧ 0 < ε₀ ∧
      ∀ (σ τ ε : ℝ) (bound : ℕ → ℝ → ℝ) (M : VarifoldMeasure (d + n))
        (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2 * τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        ∀ (S : Set (Vec n)), IsOpen S → S ⊆ ball 0 (2 * τ) → AnalyticOnNhd ℝ Φ S →
        ∀ (a : Vec n → Vec d) (β : Vec n → chart.domain) (χ : Vec n → Γ → Vec d),
          let Ξ := fun y => horizontalLinkTrace chart (a y) (β y) (χ y)
          let L := fun y => fderiv ℝ Φ y
          (∀ y ∈ S, (∀ θ, Ξ y θ ≠ 0) ∧ horizontalSliceCylinder (L y) (Ξ y) =
            centeredCylinder (L y) (chart.height (b y)).val) →
          (∀ y ∈ S, RegularAngularLinkEmbedding A (fun θ => NormedSpace.normalize (Ξ y θ))) →
          AnalyticOnNhd ℝ a S → AnalyticOnNhd ℝ (fun y => (β y).val) S → (∀ y ∈ S, (β y).val ∈ O) →
          (∀ y ∈ S, ∀ j (q : C.curvatureChartCore j),
            DifferentiableAt ℝ (fun p => χ y (A.param (C.index j) p)) q) →
          AnalyticAngularFirstJetsOn C χ S →
          AnalyticOnNhd ℝ (fun y => (L y, (b y).val)) S := by
  obtain ⟨O, hO, hO₀, hdom, hform⟩ := chart.exists_open_analytic_horizontalLinkTrace_jets C hs hk hmin hint
  obtain ⟨ε₀, hε₀, hcoord⟩ := chart.analyticOnNhd_tangentCoordinates_from_horizontalTrace C n hs hk hmin hint K hK
  refine ⟨O, ε₀, hO, hO₀, hdom, hε₀, ?_⟩
  intro σ τ ε bound M Φ b hσ hτ hτ₁ hε hε' hSimon S hS hsub hΦ a β χ Ξ L hgeom hreg ha hβ hsmall hdiff hjets
  obtain ⟨W, D, hW, hD, hWD⟩ := hjets
  obtain ⟨Y, T, hY, hT, hrep⟩ := hform n S a β χ ha hβ hsmall W D hW hD
    (fun y hy j q => ⟨(hWD y hy j q).1, (hWD y hy j q).2, hdiff y hy j q⟩)
  apply hcoord σ τ ε bound M Φ b hσ hτ hτ₁ hε hε' hSimon S hS hsub hΦ a β χ hgeom hreg
  · exact fun y hy j q => (hrep y hy j q).2.2
  · exact ⟨Y, T, hY, hT, fun y hy j q => ⟨(hrep y hy j q).1, (hrep y hy j q).2.1⟩⟩

end

end Schauder.Analyticity
