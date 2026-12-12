import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonActualRootThreshold
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonInverseCylinderRestriction
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonNearestWitnessCore
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonNormalizedGaugeFirstJet
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonRestrictedSliceSupport
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonSelectedHorizontalChart
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonUniformInverseCoverage

/-! # The smaller-box support identity under controlled annular coverage -/

namespace Schauder.Analyticity

open Metric Set

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
set_option maxHeartbeats 5500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assuming controlled coverage of the selected Simon annuli, the smaller
box has exactly the support decomposition of Lemma 2.7. The chart estimates
are computed on the same solved graphs used to glue the physical fields.
All smallness constants precede the surface and its rescalings. -/
theorem SimonData.exists_physicalSlice_with_restricted_support_of_coveredAnnuli
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧
      ∃ (Cs : ℕ → ℝ) (C R : ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε →
        SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B)
          (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q),
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ τ/32 →
            (splitCoords d n '' (weight M).support) ∩ box d n (ρ/4) =
              (P.parametrization '' {z | z.1.val ∈ cylinder n ρ} ∪ stratumGraph Φ ρ) ∩ box d n (ρ/4) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let D := annularChartCover A
  obtain ⟨U,v,hU,h0,hv,hModel,Cs,Hs,hCs,C,hC,R,η,δ,_,_,_,hδ,hηδ,ε₁,hε₁,hData⟩ :=
    SimonData.exists_initialPhysicalSlice_with_selected_graphs_of_coveredAnnuli chart n hsphere hk hl hcone hint K hK bounds
  obtain ⟨aInv,μ,haInv,hμ,hInverse⟩ := hModel.exists_horizontal_core_in_global_slice hU h0 hv
  obtain ⟨aRoot,haRoot,hRoots⟩ := hModel.exists_solvedAnnulus_roots_within_radius hU h0 hv hμ
  let a := min aInv aRoot
  have ha : 0 < a := lt_min haInv haRoot
  obtain ⟨ε₂,hε₂,hHorizontalSmall⟩ :=
    SimonLinkFamilyAgreement.exists_horizontalChartSmall_threshold_for_annularGraph chart n hsphere K hK bounds ha
  let H := Hs (l+1)
  let G := 2*(H+2*C)
  let J := D.angularC2SobolevConstant hsphere * (Cs (l+1)+H)
  let N := (9/8)*J
  let budget := 1+G+N
  have hH : 0 ≤ H := (hCs _).2
  have hG₀ : 0 ≤ G := by dsimp only [G]; positivity
  have hJ : 0 ≤ J :=
    mul_nonneg (D.angularC2SobolevConstant_nonneg hsphere) (add_nonneg (hCs _).1 hH)
  have hN : 0 ≤ N := mul_nonneg (by norm_num) hJ
  have hBudget : 0 < budget := by dsimp only [budget]; positivity
  let ε₀ := min ε₁ (min ε₂ (a/(2*budget)))
  refine ⟨U,v,hU,h0,hv,hModel,Cs,C,R,ε₀,lt_min hε₁ (lt_min hε₂ (div_pos ha (by positivity))),?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hSmall hs hCover
  have hτ₁ : τ ≤ 1 := by linarith only [hτ₂]
  have hη : η ≤ 1/64 := hηδ.trans (div_le_div_of_nonneg_right hδ (by norm_num))
  have hScale : budget*ε ≤ a/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*budget)).mp
      ((hSmall.trans (min_le_right _ _)).trans (min_le_right _ _))
    nlinarith only [h]
  obtain ⟨hAgree,q,ψ,hProfile,hFrozen,P,hSelected⟩ :=
    hData σ τ ε M Φ b hσ hτ hτ₂ hε (hSmall.trans (min_le_left _ _)) hs hCover
  have hψ (y) (θ) : ((ψ y).val θ).val = (q y).normal θ := (hProfile y).2.2.2.1 θ
  refine ⟨hAgree,q,P,?_⟩
  intro ρ hρ hρτ
  have hρ' : ρ ≤ τ := by linarith only [hρτ,hτ]
  apply (P.restricted_support_eq_iff_off_graph_covered hs hρ hρ').2
  rintro p ⟨⟨⟨X,hXS,rfl⟩,hBox⟩,hOff⟩
  have hX : splitCoords d n X ∈ box d n (τ/128) := by
    have hrad : ρ/4 ≤ τ/128 := by linarith only [hρτ]
    exact ⟨ball_subset_ball hrad hBox.1,ball_subset_ball hrad hBox.2⟩
  have hOffDensity : X ∉ densityStratum (k+n) M (surfaceVarifold (k+n) (modelCylinder Γ n)) := by
    intro hStratum
    have h2 : ρ/4 ≤ ρ/2 := by linarith only [hρ]
    apply hOff
    exact ((hs.density_eq_graph_on_smaller_box hρ hρ').subset
      ⟨⟨X,hStratum,rfl⟩,ball_subset_ball h2 hBox.1,ball_subset_ball h2 hBox.2⟩).1
  obtain ⟨c,raw,u,hRadius,hMin,hInside,_,hRaw,hHeight,hG,z,_,hz,hPoint⟩ :=
    P.exists_nearestSelectedWitnessCore_of_mem_support_small_box hSelected hδ hs hτ hXS hX hOffDensity
  have hChart (i : Fin D.count) : UnitAnnulusHorizontalChartSmall A (D.index i)
      (witnessHorizontalDomain D i) u.horizontal a := by
    rw [hRaw]
    exact hHorizontalSmall hσ hτ hτ₁ hε ((hSmall.trans (min_le_right _ _)).trans (min_le_left _ _))
      hs hAgree c raw i
  have hGraph (p : UnitAnnulusPhysicalBase Γ n) (hp : p ∈ witnessParameterRegion Γ n 2) :
      ‖u.horizontal p‖ ≤ a := by
    obtain ⟨s,θ,y⟩ := p
    obtain ⟨i,x,hx,rfl⟩ := D.covers θ
    exact (hChart i).2.1 (s,x,y) ⟨hp.1,hx,mem_ball_zero_iff.mpr hp.2⟩
  have hGC : G ≤ budget := by dsimp only [budget]; linarith only [hN]
  have hNC : N ≤ budget := by dsimp only [budget]; linarith only [hG₀]
  have hGauge (e) (he : e ∈ ball ((1,0) : Point n) (1/8)) :=
    P.norm_solvedGauge_firstJet_le hτ₁ hσ hε hC hH (hFrozen (l+1)) c u hG e he
  have hGaugeValue (e) (he : e ∈ ball ((1,0) : Point n) (1/8)) : ‖u.gauge e‖ ≤ a/2 := by
    have hg : ‖u.gauge e‖ ≤ G*ε := (hGauge e he).1.trans_eq (by dsimp only [G]; ring)
    exact hg.trans ((mul_le_mul_of_nonneg_right hGC hε).trans hScale)
  have hNormValue (e) (he : e ∈ ball ((1,0) : Point n) (1/8)) (θ : Γ) :
      ‖u.normal e θ‖ ≤ a/2 := by
    have hc₁ : c.val.1 ≤ 1 := by linarith only [c.property.1.2,hτ₁]
    have h := (le_max_left (dist e.1 (1 : ℝ)) (dist e.2 0)).trans_lt (mem_ball.mp he)
    rw [Real.dist_eq,abs_lt] at h
    have heUpper : e.1 ≤ 9/8 := by linarith only [h.2]
    calc
      _ ≤ e.1*(J*ε) := P.norm_solvedNormal_le_of_angularC2_smallness D (hCs _).1 hε hσ
        hH (hFrozen (l+1)) hψ c hc₁ u hHeight he θ
      _ ≤ (9/8)*(J*ε) := mul_le_mul_of_nonneg_right heUpper (mul_nonneg hJ hε)
      _ = N*ε := by dsimp only [N]; ring
      _ ≤ a/2 := (mul_le_mul_of_nonneg_right hNC hε).trans hScale
  have hGaugeSmall (e) (he : e ∈ ball ((1,0) : Point n) (1/8)) :
      ‖u.gauge e‖ < aInv ∧ ‖fderiv ℝ u.gauge e‖ ≤ aInv := by
    refine ⟨(hGaugeValue e he).trans_lt ((half_lt_self ha).trans_le (min_le_left _ _)),?_⟩
    have hG' : H+2*C ≤ G := by dsimp only [G]; linarith only [hH,hC]
    exact (hGauge e he).2.trans (((mul_le_mul_of_nonneg_right (hG'.trans hGC) hε).trans hScale).trans
      ((half_le_self ha.le).trans (min_le_left _ _)))
  have hActual (e) (he : e ∈ ball ((1,0) : Point n) (1/8)) := hRoots u hη
    (fun p hp => (hGraph p hp).trans (min_le_right _ _)) e he
    ((hGaugeValue e he).trans ((half_le_self ha.le).trans (min_le_right _ _)))
    (fun θ => (hNormValue e he θ).trans ((half_le_self ha.le).trans (min_le_right _ _)))
  obtain ⟨_,e,he,θ,hLift⟩ := hInverse P c u (fun i => (hChart i).mono (min_le_left _ _))
    hGaugeSmall hActual hInside hHeight hG z hz
  rw [hLift] at hPoint
  have hRadiusSmall := hs.nearestScale_lt_half_of_mem_quarter_box hτ hρ hBox hRadius hMin
  have hRep : splitCoords d n X = (Φ c.val.2,c.val.2) + c.val.1 •
      ((simonSlicePoint v u.normal u.gauge e θ).1,e.2) := hPoint
  have hCylinder := (spineRescale_mem_cylinder_of_inverse_representation hρ hBox c.property.1.1
    hRadiusSmall he hRep).1
  let x := spineRescale c.val.2 c.val.1 e
  have hx : x ∈ physicalAnnularBaseBall c.val := by
    rw [← image_spineRescale_unitBaseBall c.property.1.1]
    exact ⟨e,he,rfl⟩
  refine ⟨(⟨x,hInside e he⟩,θ),hCylinder,?_⟩
  change simonSlicePoint v P.height P.gauge x θ = splitCoords d n X
  rw [hPoint, ← simonSlicePoint_spineRescale v u.normal u.gauge (Φ c.val.2) c.property.1.1.ne']
  simp only [simonSlicePoint, ← show x = spineRescale c.val.2 c.val.1 e from rfl, hHeight hx, hG hx]

end Schauder.Analyticity
