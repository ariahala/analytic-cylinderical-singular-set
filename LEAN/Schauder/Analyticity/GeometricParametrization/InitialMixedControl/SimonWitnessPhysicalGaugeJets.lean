import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessMovingIntersectionComparison
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeAtlasOrdinaryJets

/-! # Fixed-trial physical gauge fields for the rescaled Simon witness -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff NNReal

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Ordinary bounds for both endpoint fields on the compact comparison core. -/
def UnitAnnulusGaugeEndpointFields.OrdinaryJetsOnCore
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}
    {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    {P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H}
    {u₀ u₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a : ℝ}
    (F : UnitAnnulusGaugeEndpointFields P u₀ u₁ a) (M₀ : ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) (x : UnitAnnulusGaugeParameters B d n),
    x ∈ unitAnnulusGaugeComparisonCore (B := B) (d := d) (n := n) P.threshold → ∀ angle : Γ,
      ‖iteratedFDeriv ℝ m (fun p : UnitAnnulusGaugeParameters B d n => unitAnnulusRootNormalAt F.root 0 p angle) x‖ ≤ M₀ m ∧
      ‖iteratedFDeriv ℝ m (fun p : UnitAnnulusGaugeParameters B d n => unitAnnulusRootNormalAt F.root 1 p angle) x‖ ≤
        M₀ m + P.bound m * a

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 2500000 in
/-- The same physical endpoint fields on Simon's annulus satisfy the signed trial/base
jet estimate and uniform ordinary jet bounds on a smaller compact interior.
Every constant precedes the Simon surface, spine point, and rescaling radius. -/
theorem SimonData.exists_fixedTrialPhysicalGaugeJets
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let C := annularChartCover A
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
    ∃ (D : AnnularChartCover A) (parent : Fin D.count → Fin C.count)
      (H : ℕ → ℝ) (P : UnitAnnulusPhysicalComparisonAtlas D
        (fun q : B × Γ => linkDirection (v q.1) q.2)
        (fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2)
        (fun j => witnessHorizontalDomain (n := n) C (parent j)) H),
      (∀ j, D.index j = C.index (parent j)) ∧ SimonFixedTrialModelGeometry C hsphere k n U v D parent ∧
      ∃ M₀ : ℕ → ℝ, (∀ m, 0 ≤ M₀ m) ∧ ∀ δmax : ℝ, 0 < δmax → ∃ ε₀ > 0, ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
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
            F.OrdinaryJetsOnCore M₀ := by
  intro C B
  let _ : FiniteDimensional ℝ B := finiteDimensional_linkDegreeOneSubspace A hsphere k
  let _ : ProperSpace B := FiniteDimensional.proper ℝ B
  have hInputs :=
    SimonData.exists_fixedTrialNormalIntersectionComparison_with_tolerance chart n hsphere hk hmin hint K hK bound
  rcases hInputs with ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hH,hgeom,hdata⟩
  obtain ⟨M₀,hM₀,hOrd⟩ := P.exists_ordinaryEndpointJetBound hH
    (isCompact_unitAnnulusGaugeComparisonCore (B := B) (d := d) (n := n) P.threshold)
    (unitAnnulusGaugeComparisonCore_subset_interior (B := B) (d := d) (n := n) P.threshold_pos)
  refine ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hgeom,M₀,hM₀,?_⟩
  intro δmax hδmax
  obtain ⟨ε₀,hε₀,h⟩ := hdata δmax hδmax
  refine ⟨ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  obtain ⟨hagree,hw⟩ := h σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  refine ⟨hagree,fun y hy => ⟨(hw y hy).1,?_⟩⟩
  intro ρ hρ hρτ
  obtain ⟨h,hpatch,hpair,hjets,hcomp⟩ := (hw y hy).2 ρ hρ hρτ
  obtain ⟨F⟩ := hcomp.exists_gaugeEndpointFields
  exact ⟨h,hpatch,hpair,F,hOrd _ _ _
    (fun j => ⟨(hpair j).1.mono (min_le_left _ _),(hpair j).2.mono (min_le_left _ _)⟩) hjets F⟩

end Schauder.Analyticity
