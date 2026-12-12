import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonAnnularGraph
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessNormalizedSliceComparison
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessAngularGaugeBounds
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceMixedChartComparison
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessGaugeZero
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceSolvedPhysicalGauge

/-! # Normalized angular comparison for the rescaled Simon witness -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff NNReal

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- A refined cover and the jointly smooth normalized link and transport family
used to solve physical angular slices. -/
def HasSimonGaugeModelGeometry (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k n : ℕ)
    (U : Set ↥(linkDegreeOneSubspace A k)) (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) : Prop :=
  let C := annularChartCover A
  ∃ (D : AnnularChartCover A) (parent : Fin D.count → Fin C.count),
    (∀ j, D.index j = C.index (parent j)) ∧ SimonFixedTrialModelGeometry C hsphere k n U v D parent

/-- The actual gauge-model family agrees near zero with each normalized link
chart, including at the horizontal slice label. -/
theorem HasSimonGaugeModelGeometry.exists_open_height_eq_normalizedLinkChart
    {n : ℕ} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set ↥(linkDegreeOneSubspace A k)}
    {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v) (chart : NormalizedLinkChart A k) :
    ∃ O : Set ↥(linkDegreeOneSubspace A k), IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧ O ⊆ U ∧
      ∀ β : chart.domain, β.val ∈ O → (chart.height β).val = v β.val := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hChart⟩ := hgeom
  exact hChart chart

set_option cleanup.letToHave false in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 90000 in
/-- The Simon witness and its tilted tangent cylinder have normalized angular
slices on the same annulus. The trial radius and every comparison constant
are independent of the surface, spine point, and rescaling radius. The solved
tangent fields on the full normalized annulus are similarities of their unit slice. -/
theorem SimonData.exists_normalizedTangentSliceComparison_for_graph
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧
      ∃ (D : AnnularChartCover A) (Ca : ℕ → ℝ), (∀ m, 0 ≤ Ca m) ∧
      ∃ R η δ : ℝ, 0 < R ∧ 0 < η ∧ 0 < δ ∧ δ ≤ 1/8 ∧ η ≤ δ/64 ∧
      ∃ Cg Ch : ℕ → ℝ, (∀ m, 0 ≤ Cg m ∧ 0 ≤ Ch m) ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        ∀ raw : SimonAnnularGraph chart M Φ b bound ε σ (ρ,y),
          let h := raw.horizontal
          IsHorizontalSimonPatch A θ L (Φ y,y) (splitCoords d n '' (weight M).support)
            (splitCoords d n '' regularSet (k+n) (weight M).support)
            ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
          (raw.CoversSolid → HasLocalizedHorizontalSimonImage θ L (Φ y,y)
            (splitCoords d n '' (weight M).support) ρ h) ∧
          ∃ g₀ g₁ v₀ v₁, IsNormalizedTangentAngularSlicePair A hsphere k
            (fun q : B × Γ => linkDirection (v q.1) q.2)
            (fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2)
            L θ h (ε * ρ ^ σ) Cg Ch R η g₀ g₁ v₀ v₁ ∧
            UnitSliceMixedChartJetComparison D v₀ v₁ Ca (ε * ρ ^ σ) ∧
            (∀ p ∈ witnessParameterRegion Γ n 2, ‖h p‖ ≤ δ/64) ∧
            (∀ e ∈ unitAnnulusNormalizedBase n, IsSolvedPhysicalGaugeAt A hsphere k
              (fun z : B × Γ => linkDirection (v z.1) z.2)
              (fun z : B × Γ => linkPolarNormalTransportAt (v z.1) z.2) h R η δ e (g₁ e) (v₁ e)) ∧
            ∃ q : PhysicalAngularSlice Γ B,
              (q.center,q.label) = g₁ (1,0) ∧ q.normal = v₁ (1,0) ∧
              q.IsNormalized A hsphere k (fun z : B × Γ => linkDirection (v z.1) z.2)
                (fun z : B × Γ => linkPolarNormalTransportAt (v z.1) z.2) h 1 (0 : Vec n) ∧
              ∀ ξ, (q.horizontalRadius ξ,q.horizontalAngle ξ,q.normal ξ) ∈
                ball (unitAnnulusPhysicalModel (1,ξ,(0 : Vec n))) η := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let B := ↥(linkDegreeOneSubspace A k)
  let C := annularChartCover A
  obtain ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hgeom,Cg,Ch,Mang,hC,hFields⟩ :=
    SimonData.exists_mixedSliceComparison_of_gaugeBounds_for_graph chart n hsphere hk hl hcone hint K hK bound
  have hModel : HasSimonGaugeModelGeometry A hsphere k n U v := ⟨D,parent,hi,hgeom⟩
  obtain ⟨hCore,hΘ,hT,V,rfl,hV,_⟩ := hgeom
  let v := fun b => holderHeightSection C (V b)
  let Θ := fun q : B × Γ => linkDirection (v q.1) q.2
  let T := fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2
  let G := fun j : Fin D.count => witnessHorizontalDomain (n := n) C (parent j)
  let htr := linkTranslationJetLinear_injective_of_minimalConeLink A hl hcone hsphere
  obtain ⟨_,_,hLower⟩ := SimonLinkFamilyAgreement.exists_unitAnnulusGaugeZeroComparisonData
    chart n hsphere hcone (by omega) hk K hK bound C (show (1/2 : ℝ≥0) ≤ 1 by norm_num)
    V hv hV hU h0 hΘ hT D parent hi hCore
  let q : ℝ≥0 := 1/16
  have hq : (q : ℝ) = 1/16 := by norm_num [q]
  let δ := min P.tolerance (1/8)
  have hδ : 0 < δ := lt_min P.tolerance_pos (by norm_num)
  obtain ⟨R,η,_,_,_,_,s,hR,hRP,hη₀,hηδ,hη,_,_,_,_,hs,_,_,hSolve,_⟩ :=
    hLower q (by norm_num [q]) (by norm_num [q]) (P.threshold/2) (δ/64) P.threshold
      (half_pos P.threshold_pos) (by positivity) P.threshold_pos
  have hηP : η ≤ P.tolerance/2 := hηδ.trans (by have := min_le_left P.tolerance (1/8 : ℝ); dsimp only [δ]; linarith only [this,P.tolerance_pos])
  have hdata (u : UnitAnnulusPhysicalBase Γ n → Vec d)
      (hu : ∀ j, UnitAnnulusHorizontalChartSmall A (D.index j) (G j) u s) :
      HasPhysicalGaugeComparisonData A hsphere k hl hcone Θ T u R η := by
    obtain ⟨hRts,hJets⟩ := hSolve u hu
    dsimp only [HasPhysicalGaugeComparisonData]
    intro e he
    have hr : e.1 ∈ Icc (1/2 : ℝ) 2 :=
      ⟨(by norm_num : (1/2 : ℝ) ≤ 3/4).trans he.1.1.le,he.1.2.le.trans (by norm_num)⟩
    have hy : e.2 ∈ closedBall (0 : Vec n) 1 :=
      closedBall_subset_closedBall (by norm_num : (1/2 : ℝ) ≤ 1) (ball_subset_closedBall he.2)
    obtain ⟨f,df,hd,hVal,_,hc,_⟩ := hJets e.1 hr e.2 hy
    let L := unitAnnulusGaugeModelEquiv A hsphere k e.1 htr ((by norm_num : 0 < (1/2 : ℝ)).trans_le hr.1)
    have heq : unitAnnulusGaugeModelEquiv A hsphere k (max (3/4) e.1) htr
        ((by norm_num : 0 < (3/4 : ℝ)).trans_le (le_max_left _ _)) = L := by
      dsimp only [L]
      congr 1
      exact max_eq_right he.1.1.le
    refine ⟨f, ?_⟩
    dsimp only [IsPhysicalGaugeComparisonField]
    refine ⟨?_, ?_, ?_⟩
    · intro t ht θ
      have hp : (e.1,θ,e.2) ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 := ⟨hr,mem_univ _,hy⟩
      obtain ⟨z,hz,_⟩ := hRts (e.1,θ,e.2) hp t ht
      exact ⟨⟨z,hz.1,hz.2⟩,hVal t ht θ⟩
    · rw [heq]
      calc
        _ ≤ (q : ℝ) * R := hc
        _ = R/16 := by rw [hq]; ring
    · intro t ht
      obtain ⟨hdiff,_,hpre,_⟩ := hd t ht
      rw [heq]
      change ‖L.symm.toContinuousLinearMap.comp
        (fderiv ℝ (fun x => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f x))) t) -
          ContinuousLinearMap.id ℝ (Vec d × B)‖ ≤ _
      rw [hdiff.fderiv]
      exact hpre.trans_eq hq
  obtain ⟨ε₀,hε₀,hFamily⟩ := hFields (min s (δ/64)) (lt_min hs (by positivity))
  obtain ⟨Ca,hCa,hMixed⟩ := exists_unitSliceMixedChartJetComparison A hsphere k P Cg Mang
    (fun m => (hC m).1) (fun m => (hC m).2.2)
  refine ⟨U,v,hU,h0,hv,hModel,D,Ca,hCa,R,η,δ,hR,hη₀,hδ,min_le_right _ _,hηδ,Cg,Ch,fun m => ⟨(hC m).1,(hC m).2.1⟩,min ε₀ ((R/2)/K),lt_min hε₀ (div_pos (half_pos hR) hK),?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  obtain ⟨hagree,hWitness⟩ := hFamily σ τ ε M Φ b hσ hτ hτ₂ hε (hsmall.trans (min_le_left _ _)) hSimon
  refine ⟨hagree,?_⟩
  intro y hy ρ hρ hρτ L θ raw w
  obtain ⟨hgraph,hsmall',F,hCmp,hReal,hOrd⟩ :=
    (hWitness y hy).2 ρ hρ hρτ raw.domain raw.height raw.annulus raw.jets
  have hy₂ : y ∈ ball 0 (2*τ) :=
    ball_subset_ball (by linarith only [hτ] : τ ≤ 2*τ) hy
  have htilt : ‖fderiv ℝ Φ y‖ ≤ R/2 := by
    apply (hSimon.tilt_bound y hy₂).trans
    rw [mul_comm K]
    exact (le_div_iff₀ hK).mp (hsmall.trans (min_le_right _ _))
  have hsP j := And.intro ((hsmall' j).1.mono (min_le_left _ _)) ((hsmall' j).2.mono (min_le_left _ _))
  obtain ⟨g₀,g₁,v₀,v₁,hpair,hroots,hq⟩ := normalizedTangentSlicePair_with_annularFields_of_gaugeData
    A hsphere k hl hcone P (fderiv ℝ Φ y) (linkDirection (chart.height (b y)).val) F Cg Ch hCmp
    hsP hR hRP hη
    (hdata _ (fun j => (hsmall' j).1.mono ((min_le_right _ _).trans (min_le_left _ _))))
    (hdata _ (fun j => (hsmall' j).2.mono ((min_le_right _ _).trans (min_le_left _ _)))) hηP htilt
  have hsol := F.isSolvedPhysicalGaugeOn_witness hsphere k hl hcone hsP hR
    (hRP.trans_lt (half_lt_self P.threshold_pos)) (hηP.trans (half_le_self P.tolerance_pos.le))
    (hdata _ (fun j => (hsmall' j).2.mono ((min_le_right _ _).trans (min_le_left _ _))))
    hpair.1 (fun e he ξ => (hroots e he ξ).2)
  refine ⟨hgraph.2.1,fun hcover => ⟨raw.height,hgraph.2.2.2.2.2,hcover⟩,
    g₀,g₁,v₀,v₁,hpair,hMixed F (mul_nonneg hε (Real.rpow_nonneg hρ.le _))
    hRP hpair.1 hsP hReal (fun e he j p hp t ht => hOrd j t ht e he p hp) hroots,?_,?_,hq⟩
  · intro p hp
    exact (norm_horizontalHeight_le_of_refined_chartSmall hCore (fun j => (hsmall' j).2) hp).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  · intro e he
    have h := hsol e he
    refine ⟨h.trial_le,h.moment_zero,h.roots,?_⟩
    intro t ht u hu hzero
    apply h.unique t ht u _ hzero
    intro ξ
    obtain ⟨s,angle,hnear,hr⟩ := hu ξ
    exact ⟨s,angle,ball_subset_ball (min_le_left P.tolerance _) hnear,hr⟩

set_option cleanup.letToHave false in
/-- The mixed jet comparison on each solved witness annulus. -/
theorem SimonData.exists_normalizedTangentSliceComparison_with_mixedJets
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ (D : AnnularChartCover A) (Ca : ℕ → ℝ), (∀ m, 0 ≤ Ca m) ∧
      ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ η ≤ 1/8 ∧
      ∃ Cg Ch : ℕ → ℝ, (∀ m, 0 ≤ Cg m ∧ 0 ≤ Ch m) ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
          IsHorizontalSimonPatch A θ L (Φ y,y) (splitCoords d n '' (weight M).support)
            (splitCoords d n '' regularSet (k+n) (weight M).support)
            ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
          ∃ g₀ g₁ v₀ v₁, IsNormalizedTangentAngularSlicePair A hsphere k
            (fun q : B × Γ => linkDirection (v q.1) q.2)
            (fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2)
            L θ h (ε * ρ ^ σ) Cg Ch R η g₀ g₁ v₀ v₁ ∧
            UnitSliceMixedChartJetComparison D v₀ v₁ Ca (ε * ρ ^ σ) ∧
            ∃ q : PhysicalAngularSlice Γ B,
              (q.center,q.label) = g₁ (1,0) ∧ q.normal = v₁ (1,0) ∧
              q.IsNormalized A hsphere k (fun z : B × Γ => linkDirection (v z.1) z.2)
                (fun z : B × Γ => linkPolarNormalTransportAt (v z.1) z.2) h 1 (0 : Vec n) ∧
              ∀ ξ, (q.horizontalRadius ξ,q.horizontalAngle ξ,q.normal ξ) ∈
                ball (unitAnnulusPhysicalModel (1,ξ,(0 : Vec n))) η := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,_,D,Ca,hCa,R,η,δ,hR,hη,hδ,hδ₁,hηδ,Cg,Ch,hC,ε₀,hε₀,hData⟩ :=
    SimonData.exists_normalizedTangentSliceComparison_for_graph chart n hsphere hk hl hcone hint K hK bound
  refine ⟨U,v,hU,h0,hv,D,Ca,hCa,R,η,hR,hη,by linarith only [hηδ,hδ₁,hδ],Cg,Ch,hC,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  obtain ⟨hagree,hW⟩ := hData σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  refine ⟨hagree,?_⟩
  intro y hy ρ hρ hρτ
  obtain ⟨raw⟩ := hSimon.nonempty_annularGraph (c := (ρ,y)) hy hρ hρτ
  obtain ⟨hpatch,_,g₀,g₁,v₀,v₁,hpair,hjets,_,_,hq⟩ := hW y hy ρ hρ hρτ raw
  exact ⟨raw.horizontal,hpatch,g₀,g₁,v₀,v₁,hpair,hjets,hq⟩

set_option cleanup.letToHave false in
/-- Restricting the mixed chart comparison to the unit slice preserves its angular estimates. -/
theorem SimonData.exists_normalizedTangentSliceComparison_with_angularJets
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ (D : AnnularChartCover A) (Ca : ℕ → ℝ), (∀ m, 0 ≤ Ca m) ∧
      ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ η ≤ 1/8 ∧
      ∃ Cg Ch : ℕ → ℝ, (∀ m, 0 ≤ Cg m ∧ 0 ≤ Ch m) ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
          IsHorizontalSimonPatch A θ L (Φ y,y) (splitCoords d n '' (weight M).support)
            (splitCoords d n '' regularSet (k+n) (weight M).support)
            ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
          ∃ g₀ g₁ v₀ v₁, IsNormalizedTangentAngularSlicePair A hsphere k
            (fun q : B × Γ => linkDirection (v q.1) q.2)
            (fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2)
            L θ h (ε * ρ ^ σ) Cg Ch R η g₀ g₁ v₀ v₁ ∧
            UnitSliceAngularJetComparison D (v₀ (1,0)) (v₁ (1,0)) Ca (ε * ρ ^ σ) ∧
            ∃ q : PhysicalAngularSlice Γ B,
              (q.center,q.label) = g₁ (1,0) ∧ q.normal = v₁ (1,0) ∧
              q.IsNormalized A hsphere k (fun z : B × Γ => linkDirection (v z.1) z.2)
                (fun z : B × Γ => linkPolarNormalTransportAt (v z.1) z.2) h 1 (0 : Vec n) ∧
              ∀ ξ, (q.horizontalRadius ξ,q.horizontalAngle ξ,q.normal ξ) ∈
                ball (unitAnnulusPhysicalModel (1,ξ,(0 : Vec n))) η := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,D,Ca,hCa,R,η,hR,hη₀,hη,Cg,Ch,hC,ε₀,hε₀,hData⟩ :=
    SimonData.exists_normalizedTangentSliceComparison_with_mixedJets chart n hsphere hk hl hcone hint K hK bound
  refine ⟨U,v,hU,h0,hv,D,Ca,hCa,R,η,hR,hη₀,hη,Cg,Ch,hC,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  obtain ⟨hagree,hW⟩ := hData σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  refine ⟨hagree,?_⟩
  intro y hy ρ hρ hρτ
  obtain ⟨w,hpatch,g₀,g₁,v₀,v₁,hpair,hjets,hq⟩ := hW y hy ρ hρ hρτ
  exact ⟨w,hpatch,g₀,g₁,v₀,v₁,hpair,hjets.angularAt (1,0)
    ⟨⟨by norm_num,by norm_num⟩,mem_ball_self (by norm_num)⟩,hq⟩

set_option cleanup.letToHave false in
/-- The all-order tangent and witness comparison with a single frozen unit slice. -/
theorem SimonData.exists_normalizedTangentSliceComparison
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∃ Cg Ch : ℕ → ℝ, (∀ m, 0 ≤ Cg m ∧ 0 ≤ Ch m) ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
          IsHorizontalSimonPatch A θ L (Φ y,y) (splitCoords d n '' (weight M).support)
            (splitCoords d n '' regularSet (k+n) (weight M).support)
            ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
          HasNormalizedTangentAngularSlicePair A hsphere k
            (fun q : B × Γ => linkDirection (v q.1) q.2)
            (fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2)
            L θ h (ε * ρ ^ σ) Cg Ch R η := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,_,_,_,R,η,hR,hη,_,Cg,Ch,hC,ε₀,hε₀,hData⟩ :=
    SimonData.exists_normalizedTangentSliceComparison_with_angularJets chart n hsphere hk hl hcone hint K hK bound
  refine ⟨U,v,hU,h0,hv,R,η,hR,hη,Cg,Ch,hC,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  obtain ⟨hAgree,hA⟩ := hData σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  refine ⟨hAgree,?_⟩
  intro y hy ρ hρ hρτ
  obtain ⟨w,hw,g₀,g₁,v₀,v₁,hPair,_⟩ := hA y hy ρ hρ hρτ
  exact ⟨w,hw,g₀,g₁,v₀,v₁,hPair⟩

set_option cleanup.letToHave false in
/-- The normalized witness and tangent-cylinder comparison at all Hölder orders. -/
theorem SimonData.exists_normalizedSliceComparison
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ R : ℝ, 0 < R ∧ ∃ Cg Ch : ℕ → ℝ, (∀ m, 0 ≤ Cg m ∧ 0 ≤ Ch m) ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
          IsHorizontalSimonPatch A θ L (Φ y,y) (splitCoords d n '' (weight M).support)
            (splitCoords d n '' regularSet (k+n) (weight M).support)
            ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
          HasNormalizedAngularSlicePair A hsphere k
            (fun q : B × Γ => linkDirection (v q.1) q.2)
            (fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2)
            (tangentHorizontalHeight L θ) h (ε * ρ ^ σ) Cg Ch R := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U, v, hU, h0, hv, R, _, hR, _, Cg, Ch, hC, ε₀, hε₀, hData⟩ :=
    SimonData.exists_normalizedTangentSliceComparison chart n hsphere hk hl hcone hint K hK bound
  refine ⟨U, v, hU, h0, hv, R, hR, Cg, Ch, hC, ε₀, hε₀, ?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  obtain ⟨hAgree, hAnnulus⟩ := hData σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  refine ⟨hAgree, ?_⟩
  intro y hy ρ hρ hρτ
  obtain ⟨w, hw, g₀, g₁, v₀, v₁, ⟨hg₀, hg₁, hv₀, hv₁, hGeom, hJets⟩, _⟩ :=
    hAnnulus y hy ρ hρ hρτ
  exact ⟨w, hw, g₀, g₁, v₀, v₁, hg₀, hg₁, hv₀, hv₁, hGeom, hJets⟩

end Schauder.Analyticity
