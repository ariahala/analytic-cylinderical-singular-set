import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonSliceRegularImage
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonWitnessMixedAnnularSobolev
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularGluingJets

/-! # Compatibility of the solved annular charts for Corollary 2.8 -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Radius and spine center of a rescaling in the annular comparison. -/
abbrev SimonAnnularCenter (n : ℕ) (τ : ℝ) := ↥(Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ)

def SimonAnnularCenter.spine {τ : ℝ} (c : SimonAnnularCenter n τ) : ball (0 : Vec n) τ :=
  ⟨c.val.2,c.property.2⟩

/-- Physical compatibility and estimates for the solutions on a prescribed family of aligned graphs. -/
structure SimonAnnularSliceFamily [CompactSpace Γ] (chart : NormalizedLinkChart A k)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d)
    (b : Vec n → chart.domain) (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (bounds : ℕ → ℝ → ℝ) (σ τ ε R η δ C : ℝ) (Cs : ℕ → ℝ)
    (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k))
    (raw : ∀ c : SimonAnnularCenter n τ, SimonAnnularGraph chart M Φ b bounds ε σ c.val) where
  solved : ∀ c : SimonAnnularCenter n τ, SolvedSimonAnnulus chart hsphere M Φ b v R η δ c.val
    (bounds 2 (1/2) * ε * c.val.1 ^ σ)
  horizontal_eq : ∀ c, (solved c).horizontal = (raw c).horizontal
  estimates : ∀ c, (solved c).HasSliceEstimates (q c.spine) C Cs (ε * c.val.1 ^ σ)
  overlap : ∀ i j, (raw j).CoversSolid →
    let I := physicalAnnularBaseBall i.val ∩ physicalAnnularBaseBall j.val
    EqOn (physicalAnnularGauge i.val (Φ i.val.2) (solved i).gauge)
      (physicalAnnularGauge j.val (Φ j.val.2) (solved j).gauge) I ∧
    EqOn (physicalAnnularHeight i.val (solved i).normal) (physicalAnnularHeight j.val (solved j).normal) I

  localized : ∀ c, (raw c).CoversSolid → (solved c).Localized
  rotation_small : ∀ c : SimonAnnularCenter n τ, ‖spineRotationCLM (fderiv ℝ Φ c.val.2) - 1‖ ≤ 1/32

set_option cleanup.letToHave false in
set_option maxHeartbeats 2000000 in
/-- The frozen profile is chosen once at each spine point. For any choice of raw
annuli, the estimated sections agree wherever the receiving graph covers the solid
with its controlled parameters. -/
theorem SimonData.exists_solvedAnnularSliceFamily
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧
      ∃ Cs : ℕ → ℝ, (∀ s, 0 ≤ Cs s) ∧ ∃ C ≥ 0, ∃ R η δ : ℝ,
      0 < R ∧ 0 < η ∧ 0 < δ ∧ δ ≤ 1/8 ∧ η ≤ δ/64 ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          ∀ raw : (c : SimonAnnularCenter n τ) → SimonAnnularGraph chart M Φ b bounds ε σ c.val,
            Nonempty (SimonAnnularSliceFamily chart hsphere M Φ b v bounds σ τ ε R η δ C Cs q raw) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,hModel,Cs,hCs,C,hC,R,η,δ,hR,hη,hδ,hδ₈,hηδ,ε₁,hε₁,hdata⟩ :=
    SimonData.exists_mixedAnnularSobolevEstimate_for_graph chart n hsphere hk hl hcone hint K hK bounds
  obtain ⟨ε₂,hε₂,hrot⟩ := exists_simonHorizontalInputThreshold (l := l) (k := k) d n K hK bounds
    (r := 1) (s := 1/32) one_pos (by norm_num)
  let cap := min (R/2) (δ/64)
  have hcap : 0 < cap := lt_min (half_pos hR) (by positivity)
  refine ⟨U,v,hU,h0,hv,hModel,Cs,hCs,C,hC,R,η,δ,hR,hη,hδ,hδ₈,hηδ,min (min ε₁ ε₂) (cap/K),
    lt_min (lt_min hε₁ hε₂) (div_pos hcap hK),?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  have hKε : K*ε ≤ cap := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (hsmall.trans (min_le_right _ _))
  have hsmall' := hsmall.trans (min_le_left _ _)
  obtain ⟨hag,hW⟩ := hdata σ τ ε M Φ b hσ hτ hτ₂ hε (hsmall'.trans (min_le_left _ _)) hs
  choose q χ hprofile hsections using fun y : ball (0 : Vec n) τ => hW y.val y.property
  refine ⟨hag,q,χ,hprofile,?_⟩
  intro raw
  choose u hhorizontal hlocal hest using fun c : SimonAnnularCenter n τ =>
    hsections c.spine c.val.1 c.property.1.1 c.property.1.2 (raw c)
  have hrotAt (j : SimonAnnularCenter n τ) : ‖spineRotationCLM (fderiv ℝ Φ j.val.2) - 1‖ ≤ 1/32 :=
    (hrot chart M Φ b σ τ ε hσ hτ (by linarith only [hτ,hτ₂]) hε
      (hsmall'.trans (min_le_right _ _)) hs j.val.2 j.property.2 j.val.1 j.property.1.1 j.property.1.2).2.1
  refine ⟨⟨u,hhorizontal,hest,?_,hlocal,hrotAt⟩⟩
  intro i j hj
  have hdouble : ball (0 : Vec n) τ ⊆ ball 0 (2*τ) := ball_subset_ball (by linarith only [hτ])
  exact SolvedSimonAnnulus.eqOn_overlap_of_localized hs i.property.1.1 j.property.1.1
    (hdouble i.property.2) (hdouble j.property.2) hR hδ (hδ₈.trans (by norm_num)) hηδ
    hKε (hrotAt j) (u i) (u j) (hlocal j hj)

end Schauder.Analyticity
