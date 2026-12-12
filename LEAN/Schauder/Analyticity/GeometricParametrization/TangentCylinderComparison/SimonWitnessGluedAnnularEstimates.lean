import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessAnnularFamily
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSlicePhysicalResidualJets

/-! # A single physical slice and its annular estimates -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R η δ C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {raw : (c : SimonAnnularCenter n τ) → SimonAnnularGraph chart M Φ b bounds ε σ c.val}

/-- In the unit base ball the physical fields decode to the normalized slice
of the chosen aligned graph. The comparison uses this same surface at every angle. -/
def RealizesPhysicalSimonSlices (chart : NormalizedLinkChart A k) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (bounds : ℕ → ℝ → ℝ) (σ τ ε R : ℝ)
    (V : Point n → C(Γ,Vec d)) (G : Point n → Vec d × ↥(linkDegreeOneSubspace A k)) : Prop :=
  ∀ c : SimonAnnularCenter n τ, ∃ raw : SimonAnnularGraph chart M Φ b bounds ε σ c.val,
    raw.CoversSolid ∧ ∀ e ∈ ball ((1,0) : Point n) (1/8),
    let a := annularRescaledCenter c.val.2 c.val.1 (Φ c.val.2) (Prod.fst ∘ G) e
    let β := annularRescaledLabel c.val.2 c.val.1 (Prod.snd ∘ G) e
    (a,β) ∈ ball 0 R ∧ ∃ z : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k),
      (z.center,z.label) = (a,β) ∧ z.normal = annularRescaledHeight c.val.2 c.val.1 V e ∧
      z.IsNormalized A hsphere k (fun x => linkDirection (v x.1) x.2)
        (fun x => linkPolarNormalTransportAt (v x.1) x.2) raw.horizontal e.1 e.2

set_option cleanup.letToHave false in
/-- Localizing each selected graph gives one smooth physical gauge and height on the
open union covering the punctured base. The Euclidean and angular estimates apply
to these very fields on every physical ball. -/
theorem SimonAnnularSliceFamily.exists_gluedSlice
    (F : SimonAnnularSliceFamily chart hsphere M Φ b v bounds σ τ ε R η δ C Cs q raw)
    (hcover : ∀ c, (raw c).CoversSolid) :
    ∃ (V : Point n → C(Γ,Vec d)) (G : Point n → Vec d × ↥(linkDegreeOneSubspace A k)),
      ContDiffOn ℝ ∞ V (⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val) ∧
      ContDiffOn ℝ ∞ G (⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val) ∧
      RealizesPhysicalSimonSlices chart hsphere M Φ b v bounds σ τ ε R V G ∧
      ∀ c : SimonAnnularCenter n τ,
        EqOn V (physicalAnnularHeight c.val (F.solved c).normal) (physicalAnnularBaseBall c.val) ∧
        EqOn G (physicalAnnularGauge c.val (Φ c.val.2) (F.solved c).gauge) (physicalAnnularBaseBall c.val) ∧
        (∀ α : ℝ, 0 ≤ α → α ≤ 1 → PhysicalAnnularGaugeBounds c.val G (Φ c.val.2) (fderiv ℝ Φ c.val.2)
          (q c.spine).center (q c.spine).label α (2 * (C * (ε * c.val.1 ^ σ)))) ∧
        ∀ s, PhysicalAnnularAngularSobolevBound A hsphere s (fun p => p.1⁻¹ • V p)
          (q c.spine).normal c.val.2 c.val.1 (Cs s * (ε * c.val.1 ^ σ)) := by
  obtain ⟨V,G,hVs,hGs,hpatch⟩ := exists_gluedPhysicalAnnularSlice
    (fun c : SimonAnnularCenter n τ => c.val) (fun c => c.property.1.1)
    (fun c => Φ c.val.2) (fun c => (F.solved c).normal) (fun c => (F.solved c).gauge)
    (fun c => (F.solved c).normal_smooth) (fun c => (F.solved c).gauge_smooth)
    (fun i j => (F.overlap i j (hcover j)).2) (fun i j => (F.overlap i j (hcover j)).1)
  refine ⟨V,G,hVs,hGs,?_,?_⟩
  · intro c
    refine ⟨raw c,hcover c,?_⟩
    intro e he
    obtain ⟨hheight,_,hcenter,hlabel⟩ := (hpatch c).2.2 e he
    obtain ⟨ht,z,hz,hn,hslice⟩ := (F.estimates c).1 e
      (closedBall_subset_unitAnnulusNormalizedBase n (ball_subset_closedBall he))
    rw [F.horizontal_eq c] at hslice
    dsimp only
    rw [hcenter,hlabel,hheight,Prod.eta]
    exact ⟨ht,z,hz,hn,hslice⟩
  intro c
  obtain ⟨hV,hG,_⟩ := hpatch c
  obtain ⟨_,_,hW,hS⟩ := F.estimates c
  refine ⟨hV,hG,fun α hα hα₁ => (hW α hα hα₁).physicalGaugeBounds c.property.1.1 hG
    (hGs.mono (subset_iUnion (fun i : SimonAnnularCenter n τ => physicalAnnularBaseBall i.val) c)),fun s => (hS s).of_gluedHeight hV⟩

/-- Each annulus admits a small aligned graph covering the solid on its controlled parameters. -/
def HasCoveredSimonAnnuli (chart : NormalizedLinkChart A k) (M : VarifoldMeasure (d+n))
    (Φ : Vec n → Vec d) (b : Vec n → chart.domain) (bounds : ℕ → ℝ → ℝ) (σ τ ε : ℝ) : Prop :=
  ∀ c : SimonAnnularCenter n τ, ∃ raw : SimonAnnularGraph chart M Φ b bounds ε σ c.val, raw.CoversSolid

omit [CompactSpace Γ] in
set_option cleanup.letToHave false in
/-- The localized annular input to Proposition 2.6 suffices for the physical annular estimates
of Corollary 2.8, with a common height, center, label and frozen profile throughout the base. -/
theorem SimonData.exists_gluedAnnularEstimates_of_coveredAnnuli
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ Cs : ℕ → ℝ, (∀ s, 0 ≤ Cs s) ∧ ∃ C ≥ 0, ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε →
        SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          ∃ (V : Point n → C(Γ, Vec d)) (G : Point n → Vec d × B),
          ContDiffOn ℝ ∞ V (⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val) ∧
          ContDiffOn ℝ ∞ G (⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val) ∧
          RealizesPhysicalSimonSlices chart hsphere M Φ b v bounds σ τ ε R V G ∧
          ∀ c : SimonAnnularCenter n τ,
            (∀ α : ℝ, 0 ≤ α → α ≤ 1 → PhysicalAnnularGaugeBounds c.val G (Φ c.val.2) (fderiv ℝ Φ c.val.2)
              (q c.spine).center (q c.spine).label α (C * (ε * c.val.1 ^ σ))) ∧
            ∀ s, PhysicalAnnularAngularSobolevBound A hsphere s (fun p => p.1⁻¹ • V p)
              (q c.spine).normal c.val.2 c.val.1 (Cs s * (ε * c.val.1 ^ σ)) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,_,Cs,hCs,C,hC,R,η,δ,hR,hη,_,_,_,ε₀,hε₀,hdata⟩ :=
    SimonData.exists_solvedAnnularSliceFamily chart n hsphere hk hl hcone hint K hK bounds
  refine ⟨U,v,hU,h0,hv,Cs,hCs,2*C,by positivity,R,η,hR,hη,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs hcover
  obtain ⟨hag,q,χ,hq,hF⟩ := hdata σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  choose raw hraw using hcover
  obtain ⟨F⟩ := hF raw
  obtain ⟨V,G,hV,hG,hreal,hpatch⟩ := F.exists_gluedSlice hraw
  refine ⟨hag,q,χ,hq,V,G,hV,hG,hreal,?_⟩
  intro c
  obtain ⟨_,_,hW,hS⟩ := hpatch c
  exact ⟨by simpa only [mul_assoc] using hW,hS⟩

end Schauder.Analyticity
