import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeNormalizedComparison
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonWitnessPhysicalGaugeJets

/-! # Comparing the two normalized slice gauges on a Simon annulus -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff NNReal

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2900000 in
/-- For a single horizontal height of the rescaled Simon witness, every order
of the normalized comparison follows from the center and trial Jacobian
bounds on a common smaller trial ball. The constants in front of
`ε * ρ ^ σ` precede the surface, the center and the scale. -/
theorem SimonData.exists_normalizedSliceComparison_of_gaugeBounds
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let C := annularChartCover A
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
    ∃ (D : AnnularChartCover A) (parent : Fin D.count → Fin C.count)
      (H : ℕ → ℝ) (P : UnitAnnulusPhysicalComparisonAtlas D
        (fun q : B × Γ => linkDirection (v q.1) q.2)
        (fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2)
        (fun j => witnessHorizontalDomain (n := n) C (parent j)) H),
      (∀ j, D.index j = C.index (parent j)) ∧ SimonFixedTrialModelGeometry C hsphere k n U v D parent ∧
      ∃ Cg Ch : ℕ → ℝ, (∀ m, 0 ≤ Cg m ∧ 0 ≤ Ch m) ∧ ∀ δmax : ℝ, 0 < δmax → ∃ ε₀ > 0, ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ, ‖(b y).val‖ < min P.threshold δmax ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
          IsHorizontalSimonPatch A θ L (Φ y,y) (splitCoords d n '' (weight M).support)
            (splitCoords d n '' regularSet (k+n) (weight M).support)
            ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
          (∀ j, UnitAnnulusHorizontalChartSmall A (D.index j) (witnessHorizontalDomain C (parent j))
              (tangentHorizontalHeight L θ) (min P.threshold δmax) ∧
            UnitAnnulusHorizontalChartSmall A (D.index j) (witnessHorizontalDomain C (parent j)) h (min P.threshold δmax)) ∧
          ∃ F : UnitAnnulusGaugeEndpointFields P (tangentHorizontalHeight L θ) h (ε * ρ ^ σ),
            ∀ m, HasUnitAnnulusNormalizedComparison A hsphere k hl hcone P F m (Cg m) (Ch m) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hInputs := SimonData.exists_fixedTrialPhysicalGaugeJets chart n hsphere hk hcone.1 hint K hK bound
  rcases hInputs with ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hgeom,M₀,hM₀,hData⟩
  choose Cg Ch hCg hCh hcomp using exists_physicalNormalizedSliceComparison A hsphere k hl hcone P M₀ hM₀
  refine ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hgeom,Cg,Ch,fun m => ⟨hCg m,hCh m⟩,?_⟩
  intro δmax hδmax
  obtain ⟨ε₀,hε₀,h⟩ := hData δmax hδmax
  refine ⟨min 1 ε₀,lt_min one_pos hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  obtain ⟨hagree,hW⟩ := h σ τ ε M Φ b hσ hτ hτ₂ hε (hsmall.trans (min_le_right _ _)) hs
  refine ⟨hagree,fun y hy => ⟨(hW y hy).1,?_⟩⟩
  intro ρ hρ hρτ
  obtain ⟨w,hpatch,hpair,F,hOrd⟩ := (hW y hy).2 ρ hρ hρτ
  have ha : 0 ≤ ε * ρ ^ σ := mul_nonneg hε (Real.rpow_nonneg hρ.le _)
  have ha₁ : ε * ρ ^ σ ≤ 1 :=
    (mul_le_of_le_one_right hε (Real.rpow_le_one hρ.le (by linarith only [hρτ,hτ₂]) hσ)).trans
      (hsmall.trans (min_le_left _ _))
  exact ⟨w,hpatch,hpair,F,fun m => hcomp m F ha ha₁ hOrd⟩

end Schauder.Analyticity
