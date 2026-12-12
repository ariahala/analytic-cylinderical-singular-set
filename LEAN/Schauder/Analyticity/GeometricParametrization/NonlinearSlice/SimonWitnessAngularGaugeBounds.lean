import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeNormalizedComparison
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonWitnessPhysicalGaugeJets
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeAngularOrdinaryJets

/-! # Common normalized and angular gauge estimates on a Simon annulus -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff NNReal

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2900000 in
/-- Trial, angular and normalized comparison estimates for the horizontal
height of any chosen raw Simon graph with the Proposition 2.6 jet bounds. -/
theorem SimonData.exists_mixedSliceComparison_of_gaugeBounds_for_graph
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
      ∃ Cg Ch J : ℕ → ℝ, (∀ m, 0 ≤ Cg m ∧ 0 ≤ Ch m ∧ 0 ≤ J m) ∧ ∀ δmax : ℝ, 0 < δmax → ∃ ε₀ > 0, ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ, ‖(b y).val‖ < min P.threshold δmax ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        let S := splitCoords d n '' (weight M).support
        let Reg := splitCoords d n '' regularSet (k+n) (weight M).support
        let align := fun x => inverseSpineRotation L (x - (Φ y,y))
        ∀ (W : Set (UnitAnnulusPhysicalBase Γ n)) (w : UnitAnnulusPhysicalBase Γ n → Vec d),
          RescaledSimonAnnulus A θ (align '' S) (align '' Reg) ρ (bound 2 (1/2) * ε * ρ ^ σ) W w →
          RescaledSimonHeightBounds A w bound ε ρ σ →
          let h := witnessHorizontalHeight (witnessRotatedGraphError (spineRotationCLM L) θ w)
          IsHorizontalSimonComparisonOfGraph C L θ (Φ y,y) S Reg ρ (bound 2 (1/2) * ε * ρ ^ σ)
            (min P.threshold δmax) H (ε * ρ ^ σ) w ∧
          (∀ j, UnitAnnulusHorizontalChartSmall A (D.index j) (witnessHorizontalDomain C (parent j))
              (tangentHorizontalHeight L θ) (min P.threshold δmax) ∧
            UnitAnnulusHorizontalChartSmall A (D.index j) (witnessHorizontalDomain C (parent j)) h (min P.threshold δmax)) ∧
          ∃ F : UnitAnnulusGaugeEndpointFields P (tangentHorizontalHeight L θ) h (ε * ρ ^ σ),
            (∀ m, HasUnitAnnulusNormalizedComparison A hsphere k hl hcone P F m (Cg m) (Ch m)) ∧
            P.Realizes (tangentHorizontalHeight L θ) h (ε * ρ ^ σ) ∧
            ∀ (j : Fin D.count) (t : Vec d × B), ‖t‖ ≤ P.threshold / 2 →
              ∀ e ∈ unitAnnulusNormalizedBase n, ∀ p ∈ closedBall (D.center j) (D.radius j), ∀ m,
                ‖iteratedFDeriv ℝ m (unitAnnulusRootNormalChart A (D.index j) F.root 0)
                  (t.1, (t.2, p), e)‖ ≤ J m := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let B := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ B := finiteDimensional_linkDegreeOneSubspace A hsphere k
  let _ : ProperSpace B := FiniteDimensional.proper ℝ B
  obtain ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hH,hgeom,hData⟩ :=
    SimonData.exists_fixedTrialNormalIntersectionComparison_with_tolerance_for_graph chart n hsphere hk hcone.1 hint K hK bound
  obtain ⟨M₀,hM₀,hOrd⟩ := P.exists_ordinaryEndpointJetBound hH
    (isCompact_unitAnnulusGaugeComparisonCore (B := B) (d := d) (n := n) P.threshold)
    (unitAnnulusGaugeComparisonCore_subset_interior (B := B) (d := d) (n := n) P.threshold_pos)
  obtain ⟨J,hJ,hAngular⟩ := P.exists_ordinaryAngularChartJetBoundOnBase hH
  choose Cg Ch hCg hCh hGauge using exists_physicalNormalizedSliceComparison A hsphere k hl hcone P M₀ hM₀
  refine ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hgeom,Cg,Ch,J,fun m => ⟨hCg m,hCh m,hJ m⟩,?_⟩
  intro δmax hδmax
  obtain ⟨ε₀,hε₀,h⟩ := hData δmax hδmax
  refine ⟨min 1 ε₀, lt_min one_pos hε₀, ?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  obtain ⟨hagree,hW⟩ := h σ τ ε M Φ b hσ hτ hτ₂ hε (hsmall.trans (min_le_right _ _)) hs
  refine ⟨hagree,fun y hy => ⟨(hW y hy).1,?_⟩⟩
  intro ρ hρ hρτ L θ S Reg align W w hw hRawJets h
  obtain ⟨hgraph,hpair,hjets,hcomp⟩ := (hW y hy).2 ρ hρ hρτ W w hw hRawJets
  obtain ⟨F⟩ := hcomp.exists_gaugeEndpointFields
  have ha : 0 ≤ ε * ρ ^ σ := mul_nonneg hε (Real.rpow_nonneg hρ.le _)
  have ha₁ : ε * ρ ^ σ ≤ 1 :=
    (mul_le_of_le_one_right hε (Real.rpow_le_one hρ.le (by linarith only [hρτ,hτ₂]) hσ)).trans
      (hsmall.trans (min_le_left _ _))
  have hpair' (j : Fin D.count) := And.intro
    ((hpair j).1.mono (min_le_left P.threshold δmax)) ((hpair j).2.mono (min_le_left P.threshold δmax))
  exact ⟨hgraph,hpair,F,fun m => hGauge m F ha ha₁ (hOrd _ _ _ hpair' hjets F),
    hcomp,hAngular _ _ _ hpair' hjets F⟩

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2900000 in
/-- The physical fields used for the normalized comparison also supply ordinary
mixed angular and trial jets of the tangent reference on each closed chart core.
The comparison constants and all reference jet bounds precede the Simon data. -/
theorem SimonData.exists_mixedSliceComparison_of_gaugeBounds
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
      ∃ Cg Ch J : ℕ → ℝ, (∀ m, 0 ≤ Cg m ∧ 0 ≤ Ch m ∧ 0 ≤ J m) ∧ ∀ δmax : ℝ, 0 < δmax → ∃ ε₀ > 0, ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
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
            (∀ m, HasUnitAnnulusNormalizedComparison A hsphere k hl hcone P F m (Cg m) (Ch m)) ∧
            P.Realizes (tangentHorizontalHeight L θ) h (ε * ρ ^ σ) ∧
            ∀ (j : Fin D.count) (t : Vec d × B), ‖t‖ ≤ P.threshold / 2 →
              ∀ e ∈ unitAnnulusNormalizedBase n, ∀ p ∈ closedBall (D.center j) (D.radius j), ∀ m,
                ‖iteratedFDeriv ℝ m (unitAnnulusRootNormalChart A (D.index j) F.root 0)
                  (t.1, (t.2, p), e)‖ ≤ J m := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hgeom,Cg,Ch,J,hC,hData⟩ :=
    SimonData.exists_mixedSliceComparison_of_gaugeBounds_for_graph
      chart n hsphere hk hl hcone hint K hK bound
  refine ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hgeom,Cg,Ch,J,hC,?_⟩
  intro δ hδ
  obtain ⟨ε₀,hε₀,hdata⟩ := hData δ hδ
  refine ⟨ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  obtain ⟨hagree,hW⟩ := hdata σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  refine ⟨hagree,fun y hy => ⟨(hW y hy).1,?_⟩⟩
  intro ρ hρ hρτ
  obtain ⟨W,w,hw,hjets⟩ := hs.annular.exists_rescaledSimonAnnulus_with_jets hy hρ hρτ
  obtain ⟨hgraph,hpair,F,hCmp,hReal,hOrd⟩ := (hW y hy).2 ρ hρ hρτ W w hw hjets
  exact ⟨_,hgraph.2.1,hpair,F,hCmp,hReal,hOrd⟩

set_option cleanup.letToHave false in
/-- Specialization of the uniform mixed reference bounds to the central slice. -/
theorem SimonData.exists_angularSliceComparison_of_gaugeBounds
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
      ∃ Cg Ch J : ℕ → ℝ, (∀ m, 0 ≤ Cg m ∧ 0 ≤ Ch m ∧ 0 ≤ J m) ∧ ∀ δmax : ℝ, 0 < δmax → ∃ ε₀ > 0, ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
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
            (∀ m, HasUnitAnnulusNormalizedComparison A hsphere k hl hcone P F m (Cg m) (Ch m)) ∧
            P.Realizes (tangentHorizontalHeight L θ) h (ε * ρ ^ σ) ∧
            ∀ (j : Fin D.count) (t : Vec d × B), ‖t‖ ≤ P.threshold / 2 →
              ∀ p ∈ closedBall (D.center j) (D.radius j), ∀ m,
                ‖iteratedFDeriv ℝ m (unitAnnulusRootNormalChart A (D.index j) F.root 0)
                  (t.1, (t.2, p), 1, 0)‖ ≤ J m := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hgeom,Cg,Ch,J,hC,h⟩ :=
    SimonData.exists_mixedSliceComparison_of_gaugeBounds chart n hsphere hk hl hcone hint K hK bound
  refine ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hgeom,Cg,Ch,J,hC,?_⟩
  intro δ hδ
  obtain ⟨ε₀,hε₀,hdata⟩ := h δ hδ
  refine ⟨ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  obtain ⟨hagree,hW⟩ := hdata σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  refine ⟨hagree,fun y hy => ⟨(hW y hy).1,?_⟩⟩
  intro ρ hρ hρτ
  obtain ⟨w,hpatch,hsmall',F,hCmp,hReal,hOrd⟩ := (hW y hy).2 ρ hρ hρτ
  exact ⟨w,hpatch,hsmall',F,hCmp,hReal,fun j t ht => hOrd j t ht (1,0)
    ⟨⟨by norm_num,by norm_num⟩, mem_ball_self (by norm_num)⟩⟩

end Schauder.Analyticity
