import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxGauge
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonSliceFromAnnularCoverage

/-! # The physical angular flux bound on the canonical Simon witness -/

namespace Schauder.Analyticity

open Metric Module Set
open scoped NNReal

variable {d l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
set_option maxHeartbeats 1300000 in
/-- On the canonical embedded slice supplied by Simon data and stationarity,
the full angular flux has mixed order `s+1` norm at most `A₁ * ε`. Its
first-order Taylor remainder has norm at most `A₂ * ε²`. The cover, both
constants, and the admissible excess are fixed before the physical data. -/
theorem SimonData.exists_physicalAngularFlux
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ)
    (s : ℕ) (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (D : AnnularChartCover A) (A₁ A₂ : ℝ), 0 ≤ A₁ ∧ 0 ≤ A₂ ∧
      ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧
      ∃ (Cs : ℕ → ℝ) (C R J D₀ μ ε₀ : ℝ), 0 < μ ∧ 0 < ε₀ ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 < σ → σ ≤ 1 → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        IsMultiplicityOneStationary (k+n) M → ∃ τ' ∈ Ioo (0 : ℝ) (τ/1024),
          SimonLinkFamilyAgreement chart U v b τ' ∧
          ∃ (q : ball (0 : Vec n) τ' → PhysicalAngularSlice Γ B)
            (S : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ' ε R C Cs q),
            (∀ p : SimonAnnularCenter n τ', (S.gauge p.val).2 ∈ U) ∧
            S.IsCanonicalAtScale μ ∧ S.EmbeddedRegularSlice (annularChartCover A) J D₀ ∧
            ∀ α : ℝ≥0, (α : ℝ) ≤ σ → S.HasAngularFluxEstimate D hk s hm α (A₁*ε) (A₂*ε^2) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,hg,Cs,Hs,C₀,hCs,C,J,D₀,hC,hJ,hD,R,η,hR,hη,μ,hμ,e,he,hSlice⟩ :=
    SimonData.exists_canonicalEmbeddedInitialSlice_of_coveredAnnuli chart n hsphere hk hl hcone hint K hK bounds
  obtain ⟨D,L,hL,δ,hδ,hFlux⟩ := hg.exists_physicalAngularFluxBound chart hk hcone.1 hint s hm
  obtain ⟨f,hf,hCover⟩ := chart.exists_excess_threshold_hasCoveredSimonAnnuli (n := n) hsphere hk K hK bounds
  let W := 18*(C + Cs s) + 3*(Hs s)
  have hW : 0 ≤ W := by dsimp only [W]; positivity [(hCs s).1, (hCs s).2.1]
  have hden : 0 < W + 1 := by positivity
  let ε₀ := min (min e f) ((δ/2)/(W+1))
  have hε₀ : 0 < ε₀ := lt_min (lt_min he hf) (div_pos (half_pos hδ) hden)
  refine ⟨D,L*W,L*W^2,mul_nonneg hL hW,mul_nonneg hL (sq_nonneg W),
    U,v,hU,h0,hv,hg,Cs,C,R,J,D₀,μ,ε₀,hμ,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hσ₁ hτ hτ₂ hε hs hData hM
  have hlim := hs.trans (min_le_left (min e f) ((δ/2)/(W+1)))
  obtain ⟨τ',hτ',hData',hAnnuli⟩ := hCover hσ hτ (by linarith only [hτ₂,hτ]) hε
    (hlim.trans (min_le_right _ _)) hData hM
  have hτ'₂ : 2*τ' ≤ 1 := by linarith only [hτ'.2,hτ₂,hτ]
  obtain ⟨hag,q,χ,hq,hFrozen,S,hlabel,hcan,hEmbed,_⟩ :=
    hSlice σ τ' ε M Φ b hσ hσ₁ hτ'.1 hτ'₂ hε (hlim.trans (min_le_left _ _)) hData' hAnnuli
  refine ⟨τ',hτ',hag,q,S,hlabel,hcan,hEmbed,?_⟩
  intro α hασ
  have hχ (y) (θ) : ((χ y).val θ).val = (q y).normal θ := (hq y).2.2.2.1 θ
  have hsmall : W * ε < δ := by
    have hb := (le_div_iff₀ hden).mp (hs.trans (min_le_right (min e f) ((δ/2)/(W+1))))
    linarith only [hb,hε,hδ,mul_add ε W 1,mul_comm ε W,mul_one ε]
  have h := hFlux S hτ'.1 (by linarith only [hτ'₂,hτ'.1]) hασ hσ₁ hε hC
    (fun t => (hCs t).1) (hCs s).2.1 hχ (hFrozen s) hsmall
  change S.HasAngularFluxEstimate D hk s hm α (L*(W*ε)) (L*(W*ε)^2) at h
  simpa only [mul_pow, mul_assoc] using h

end Schauder.Analyticity
