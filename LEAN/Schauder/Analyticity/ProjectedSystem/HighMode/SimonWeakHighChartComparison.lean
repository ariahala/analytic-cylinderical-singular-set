import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighSmoothCompatibility
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighInputsEvaluation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighEulerBalance
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighEulerRegularity
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRemainder
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighSource
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceSobolevProof

/-! # Identifying the weak chart moment by finite smooth high variations -/

namespace Schauder.Analyticity
open Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ContDiff InnerProductSpace Topology
noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

open private highPhysicalTestedBalance_congr_germ from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceTaylorCancellation
open private weakTranslationFields weakTranslationInputCLM weakTranslationDivergenceInput_eq_clm
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
open private upperFluxInputCLM upperFluxInput_eq_clm from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighInputsChart

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option maxRecDepth 2200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option cleanup.letToHave false

private theorem smoothHighMoment_eq_model_sub_euler
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0) (hk₂ : 2 ≤ k)
    (hk : k = l+1) (hmin : is_minimal_spherical_link A) {R : ℝ}
    (S : SimonTranslationTrial A hs k n R) {p : Point n} (hp : p ∈ cylinder n R)
    (hlabel : S.label p ∈ U) (hReg : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      0 < simonAreaFirstJetDensity A v hk (D.index i) x
        (simonPhysicalFieldJet A S.center S.label S.field p (D.index i) x))
    (η : SmoothNormalSection A) (hη : is_high_link_section A k (smoothLinkSobolev A hs 0 η)) :
    -simonHighCombinedChartMoment D v hk S.center S.label S.field p η =
      ⟪simonScaledHighJacobi A hs k S.heightSection p, (smoothLinkSobolev A hs 0 η).val⟫_ℝ -
      simonPhysicalTestedBalance A D v hk S.center S.label S.field 0 0 (simonJacobiFixedField A η) p /
        p.1^(k-2) := by
  have h := hg.highSourceTested_eq_neg_eulerTaylorRemainder hU h0 hv hmin hk₂ hk D chart
    (cylinderOpens n R).isOpen S.center S.label S.field S.heightSection S.smoothCenter
    S.smoothLabel S.smoothFieldChart S.heightSection_eq S.high η hη hp hp.1.1
  have hh := hg.highEulerTaylor_eq_combinedChartMoment D hU h0 hv hk₂ hk S hp hlabel hReg η
  have he : simonJacobiFixedField A ∘ S.heightSection =ᶠ[𝓝 p] S.field := by
    filter_upwards [(cylinderOpens n R).isOpen.mem_nhds hp] with q hq
    exact ContinuousMap.ext (S.heightSection_eq q hq)
  have heq := highPhysicalTestedBalance_congr_germ (v := v) D hk
      (EventuallyEq.rfl (f := S.center)) (EventuallyEq.rfl (f := S.label)) he (simonJacobiFixedField A η)
  unfold simonHighSourceTested simonHighEulerTested at h
  rw [heq] at h
  exact ((congrArg Neg.neg hh).symm.trans h.symm)

/-- The Taylor moment of the actual weak physical field is the model
Jacobi pairing minus its normalized first variation. The radius of the
chart neighborhood is independent of the test, the base point and R. -/
theorem HasSimonGaugeModelGeometry.exists_weakHigh_physical_pairing
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    (hk₂ : 2 ≤ k) (hk : k = l+1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) :
    let hm' : finrank ℝ (Vec l) < 2*((s+2:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
    let ht : (finrank ℝ (Vec l):ℝ)/2+2 < ((s+3:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
    ∃ δ > (0:ℝ), ∀ {R : ℝ} (T : SimonWeakTranslationTrial A k n (s+3) R) (p : Point n),
      p ∈ cylinder n R →
      ‖(D.weakTranslationDivergenceInput hs e hm T.height T.center T.label p).1‖ < δ →
      ‖T.upperFluxInput D hs e hm' p‖ < δ → ∀ η : SmoothNormalSection A,
      is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
      -simonHighCombinedChartMoment D v hk T.center T.label (T.physicalHeight hs ht) p η =
        ⟪simonWeakScaledHighJacobi A hs (by omega) k T.height p,(smoothLinkSobolev A hs 0 η).val⟫_ℝ -
        T.highEulerTested hs D v hk ht p η := by
  intro hm' ht
  obtain ⟨ξ,hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  obtain ⟨V,_,_,a,ha,_,hcV,_,hPair⟩ := hg.exists_highSobolevTaylor_of_chartInputs chart D hv hk hmin hint hm ξ
  obtain ⟨b,hb,hEuler⟩ := hg.exists_continuous_highPhysicalBalance chart D hk hk₂ hmin hint hm ξ
  obtain ⟨g,hg₀,hreg⟩ := hg.exists_small_representedJet_regular D hk hU h0 hv hm ξ
  let δ := min a (min b g)
  have haδ : δ ≤ a := min_le_left _ _
  have hbδ : δ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hgδ : δ ≤ g := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,lt_min ha (lt_min hb hg₀),?_⟩
  intro R T p hp hz hy η hη
  let W := SimonWeakTranslationTrial A k n (s+3) R
  let Z (t : W) := D.weakTranslationDivergenceInput hs e hm t.height t.center t.label
  let Y (t : W) := t.upperFluxInput D hs e hm'
  let L := (linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le (s+1)))
  let w := (smoothLinkSobolev A hs 0 η).val
  obtain ⟨Q,hcQ,hQ⟩ := hEuler η
  have hder (t : W) (j : Fin (n+1)) := D.weakTranslationDivergenceInput_derivative hs e hm
    t.height t.center t.label hp (t.contDiffOn_center.contDiffAt ((cylinderOpens n R).isOpen.mem_nhds hp))
      (t.contDiffOn_label.contDiffAt ((cylinderOpens n R).isOpen.mem_nhds hp)) t.contDiffOn_divided j
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ cylinder n R := (cylinderOpens n R).isOpen.mem_nhds hp
  have hVof (t : W) (a₀ : Point n → Vec d) (b₀ : Point n → linkDegreeOneSubspace A k)
      (H : Point n → C(Γ,Vec d)) (hrZ : ∀ᶠ q in 𝓝 p, RepresentsTranslationJet D hm ξ (Z t q).1
        (fun i x => simonTranslationCovariantTrialJet A a₀ b₀ H q (D.index i) x))
      (hrY : RepresentsTranslationJet D hm' ξ (Y t p)
        (fun i x => simonTranslationCovariantTrialJet A a₀ b₀ H p (D.index i) x))
      (zsmall : ‖(Z t p).1‖ < δ) (ysmall : ‖Y t p‖ < δ) :
      ⟪L (V (Z t p) (Y t p)),w⟫_ℝ = -simonHighCombinedChartMoment D v hk a₀ b₀ H p η ∧
      simonPhysicalTestedBalance A D v hk a₀ b₀ H 0 0 (simonJacobiFixedField A η) p / p.1^(k-2) =
        Q (Z t p) := by
    have hd := (hder t 0).1
    have hd' (j) := (hder t j).2
    have hzNear := hd.continuousAt.norm.eventually (gt_mem_nhds (zsmall.trans_le haδ))
    exact ⟨hPair _ _ _ (Z t) (Y t) p (hzNear.and hrZ) (ysmall.trans_le haδ) hrY hd hd' η hη,
      hQ _ _ _ _ p _ hp.1.1 (zsmall.trans_le hbδ) hd hd' hrZ⟩
  have hlow (t : W) : ∀ᶠ q in 𝓝 p, RepresentsTranslationJet D hm ξ (Z t q).1
      (fun i x => simonTranslationCovariantTrialJet A t.center t.label (t.physicalHeight hs ht) q (D.index i) x) :=
    hNear.mono fun q hq => t.represents_weakTranslationJetInput hs D e hm ξ hξ hq
  have hupper (t : W) := t.represents_upperFluxInput hs D e hm hm' ξ hξ hp
  obtain ⟨hVT,hQT⟩ := hVof T _ _ _ (hlow T) (hupper T) hz hy
  change _ = _ - simonPhysicalTestedBalance A D v hk _ _ _ _ _ _ _ / _
  rw [←hVT,hQT]
  obtain ⟨S,hfields,hJac⟩ := T.exists_tendsto_smooth_high_data (hs := hs) hp
  let t (i : ℕ) : W := (S i).toWeakMixed
  have zlim : Tendsto (fun i => Z (t i) p) atTop (𝓝 (Z T p)) := by
    have he (u : W) := weakTranslationDivergenceInput_eq_clm D hs e hm u.height u.center u.label
      hp u.contDiffOn_divided
    simp only [Z,he]
    exact (weakTranslationInputCLM D hs e hm).continuous.continuousAt.tendsto.comp hfields
  have ylim : Tendsto (fun i => Y (t i) p) atTop (𝓝 (Y T p)) := by
    simp only [Y,upperFluxInput_eq_clm _ D hs e hm' hp]
    exact (upperFluxInputCLM D hs e hm').continuous.continuousAt.tendsto.comp hfields
  have hVlim := (hcV _ _ (hz.trans_le haδ) (hy.trans_le haδ)).tendsto.comp (zlim.prodMk_nhds ylim)
  have hL := (L.continuous.continuousAt.tendsto.comp hVlim).inner (𝕜 := ℝ) (tendsto_const_nhds (x := w))
  have hR := (hJac.inner (𝕜 := ℝ) (tendsto_const_nhds (x := w))).sub ((hcQ _ (hz.trans_le hbδ)).tendsto.comp zlim)
  apply tendsto_nhds_unique_of_eventuallyEq hL hR
  have hZ := (((continuous_fst.tendsto (Z T p)).comp zlim).norm).eventually (gt_mem_nhds hz)
  have hY := ylim.norm.eventually (gt_mem_nhds hy)
  filter_upwards [hZ,hY] with i hi hi'
  let S' := S i
  have hH := S'.toWeakMixed_physicalHeight_germ ht hp
  have hcov := simonTranslationCovariantTrialJet_eventuallyEq (A := A)
    (EventuallyEq.rfl (f := S'.center)) (EventuallyEq.rfl (f := S'.label)) hH
  have hZ' : ∀ᶠ q in 𝓝 p, RepresentsTranslationJet D hm ξ (Z (t i) q).1
      (fun j x => simonTranslationCovariantTrialJet A S'.center S'.label S'.field q (D.index j) x) := by
    filter_upwards [hlow (t i),hcov] with q hzq he
    intro j x hx
    exact ⟨(hzq j x hx).1,((hzq j x hx).2).trans (he (D.index j) x)⟩
  have hP : RepresentsTranslationJet D hm' ξ (Y (t i) p)
      (fun j x => simonTranslationCovariantTrialJet A S'.center S'.label S'.field p (D.index j) x) := by
    intro j x hx
    exact ⟨(hupper (t i) j x hx).1,((hupper (t i) j x hx).2).trans (hcov.self_of_nhds (D.index j) x)⟩
  obtain ⟨hV',hQ'⟩ := hVof (t i) S'.center S'.label S'.field hZ' hP hi hi'
  obtain ⟨hlabel,hpos⟩ := hreg S'.center S'.label S'.field p _ (hi.trans_le hgδ) hZ'.self_of_nhds
  exact hV'.trans ((smoothHighMoment_eq_model_sub_euler hg chart D hU h0 hv hk₂ hk hmin S' hp
    hlabel hpos η hη).trans (congrArg (_ - ·) hQ'))

end
end Schauder.Analyticity
