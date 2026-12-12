import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnulusUniformMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonCoveredSliceSupportEquality
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonEmbeddedInitialSlice

/-! # The covered physical slice and its initial mixed control from Simon data -/

namespace Schauder.Analyticity

open Metric Set
open scoped NNReal

variable {d l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The support identity of Lemma 2.7 on a neighborhood of the origin.
Uniform coverage follows from the original Simon data and stationarity. -/
theorem SimonData.exists_physicalSlice_with_restricted_support
    (chart : NormalizedLinkChart A k) (n : ℕ) (hs : ∀ a : Γ, ‖a.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hs k n U v ∧
      ∃ (Cs : ℕ → ℝ) (C R : ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 < σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        IsMultiplicityOneStationary (k+n) M → ∃ τ' ∈ Ioo (0 : ℝ) (τ/1024),
          SimonLinkFamilyAgreement chart U v b τ' ∧
          ∃ (q : ball (0 : Vec n) τ' → PhysicalAngularSlice Γ B)
            (P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ' ε R C Cs q),
            ∀ ρ : ℝ, 0 < ρ → ρ ≤ τ'/32 →
              (splitCoords d n '' (weight M).support) ∩ box d n (ρ/4) =
                (P.parametrization '' {z | z.1.val ∈ cylinder n ρ} ∪ stratumGraph Φ ρ) ∩ box d n (ρ/4) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,hGeom,Cs,C,R,e,he,hSlice⟩ :=
    SimonData.exists_physicalSlice_with_restricted_support_of_coveredAnnuli chart n hs hk hl hcone hint K hK bounds
  obtain ⟨f,hf,hCover⟩ := chart.exists_excess_threshold_hasCoveredSimonAnnuli (n := n) hs hk K hK bounds
  refine ⟨U,v,hU,h0,hv,hGeom,Cs,C,R,min e f,lt_min he hf,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hSmall hData hM
  obtain ⟨τ',hτ',hData',hAnnuli⟩ := hCover hσ hτ (by linarith only [hτ₂,hτ]) hε
    (hSmall.trans (min_le_right _ _)) hData hM
  refine ⟨τ',hτ',hSlice σ τ' ε M Φ b hσ.le hτ'.1 ?_ hε
    (hSmall.trans (min_le_left _ _)) hData' hAnnuli⟩
  linarith only [hτ'.2,hτ₂,hτ]

/-- The smooth unit fields, four traces, and mixed bound of Corollary 2.8
on one covered physical slice, starting from the original Simon data. -/
theorem SimonData.exists_initialMixedControl
    (chart : NormalizedLinkChart A k) (n : ℕ) (hs : ∀ a : Γ, ‖a.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ Cs Hs C₀ : ℕ → ℝ, (∀ s, 0 ≤ Cs s ∧ 0 ≤ Hs s ∧ 0 < C₀ s) ∧
      ∃ C J D₀ : ℝ, 0 ≤ C ∧ 0 ≤ J ∧ 0 ≤ D₀ ∧ ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 < σ → σ ≤ 1 → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        IsMultiplicityOneStationary (k+n) M → ∃ τ' ∈ Ioo (0 : ℝ) (τ/1024),
          SimonLinkFamilyAgreement chart U v b τ' ∧
          ∃ (q : ball (0 : Vec n) τ' → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ' → SmoothNormalSection A),
            (∀ y, IsFrozenSimonProfile chart hs Φ b v R η y.val (q y) (χ y)) ∧
            (∀ s, FrozenSimonHolderEstimate A hs k s Φ q χ σ (Hs s*ε)) ∧
            ∃ P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ' ε R C Cs q,
              P.EmbeddedRegularSlice (annularChartCover A) J D₀ ∧ P.HasSmoothUnitFields ∧ P.HasSpineTraces χ ∧
              (∀ (s : ℕ) (hs : 2 ≤ s) (α : ℝ≥0), (α : ℝ) ≤ σ → P.HasUnitMixedControl s hs α (C₀ s*ε)) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,Cs,Hs,C₀,hCs,C,J,D₀,hC,hJ,hD,R,η,hR,hη,e,he,hMixed⟩ :=
    SimonData.exists_embeddedInitialSlice_of_coveredAnnuli chart n hs hk hl hcone hint K hK bounds
  obtain ⟨f,hf,hCover⟩ := chart.exists_excess_threshold_hasCoveredSimonAnnuli (n := n) hs hk K hK bounds
  refine ⟨U,v,hU,h0,hv,Cs,Hs,C₀,hCs,C,J,D₀,hC,hJ,hD,R,η,hR,hη,min e f,lt_min he hf,?_⟩
  intro σ τ ε M Φ b hσ hσ₁ hτ hτ₂ hε hSmall hData hM
  obtain ⟨τ',hτ',hData',hAnnuli⟩ := hCover hσ hτ (by linarith only [hτ₂,hτ]) hε
    (hSmall.trans (min_le_right _ _)) hData hM
  have hτ'₂ : 2*τ' ≤ 1 := by linarith only [hτ'.2,hτ₂,hτ]
  exact ⟨τ',hτ',hMixed σ τ' ε M Φ b hσ hσ₁ hτ'.1 hτ'₂ hε
    (hSmall.trans (min_le_left _ _)) hData' hAnnuli⟩

end Schauder.Analyticity
