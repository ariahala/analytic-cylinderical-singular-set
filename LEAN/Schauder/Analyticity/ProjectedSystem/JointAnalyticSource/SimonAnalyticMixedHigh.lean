import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedHighChart
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighPhysicalBounds

/-! # The analytic physical high source on the normalized mixed jets -/

namespace Schauder.Analyticity
open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal InnerProductSpace Topology
noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}
open private SharpFields sharpFields sharpChartInputCLM exists_mixedBounds_sharpFields_map
  from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighSharpInputs
open private HigherQ HigherG represents_sharp_chart_inputs from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighStrongEvaluation
open private weakTranslationInputCLM weakTranslationDivergenceInput_eq_clm from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
open private upperFluxInputCLM upperFluxInput_eq_clm from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighInputsChart
open private weakHigh_value_mem from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighIdentification
open private norm_le_of_tripleHolder from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

open private exists_analyticHighAffinePairing from Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedHighChart

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 8000000
set_option maxRecDepth 1800
set_option cleanup.letToHave false

private theorem analyticFlat_precomp {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : X →L[ℝ] E) (V : E → F) (ha : AnalyticAt ℝ V 0)
    (h₀ : V 0 = 0) (h₁ : fderiv ℝ V 0 = 0) :
    AnalyticAt ℝ (V ∘ L) 0 ∧ (V ∘ L) 0 = 0 ∧ fderiv ℝ (V ∘ L) 0 = 0 := by
  have ha' : AnalyticAt ℝ V (L 0) := by simpa only [map_zero] using ha
  have hd : HasFDerivAt (𝕜 := ℝ) V 0 (L 0) := by
    simpa only [map_zero,h₁] using ha.differentiableAt.hasFDerivAt
  exact ⟨ha'.comp (L.analyticAt 0),(congrArg V (map_zero L)).trans h₀,
    (hd.comp 0 L.hasFDerivAt).fderiv.trans (ContinuousLinearMap.zero_comp _)⟩

/-- The physical high source at full angular order is an analytic function of the independent
mixed jets. Its value and its full Fréchet derivative vanish at the model. -/
theorem HasSimonGaugeModelGeometry.exists_analyticMixedHighSource
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    (hk₂ : 2 ≤ k) (hk : k = l+1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (ht : (finrank ℝ (Vec l) : ℝ)/2+2 < ((s+3:ℕ):ℝ)) :
    ∃ Q : SharpFields A k n s → LinkSobolev A (s+3),
      AnalyticAt ℝ Q 0 ∧ Q 0 = 0 ∧ fderiv ℝ Q 0 = 0 ∧
      (∀ x, is_high_link_section A k (Q x)) ∧
      ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (α : ℝ≥0) {R : ℝ} (T : SimonWeakTranslationTrial A k n (s+3) R),
        T.mixedSeminorm α < (δ:ℝ≥0∞) → ∀ p ∈ cylinder n R,
        T.IsPhysicalHighSource hs D v hk ht p
          (lowerLinkJet A (Nat.zero_le (s+3)) (Q (sharpFields T p))) := by
  classical
  have hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ) := by
    have hdim := ht
    push_cast at hdim ⊢
    linarith only [hdim]
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hs k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  obtain ⟨ξ,hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  have hm' : finrank ℝ (Vec l) < 2*((s+2:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
  have hM : finrank ℝ (Vec l) < 2*((s+3:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
  have hM' : finrank ℝ (Vec l) < 2*((s+4:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
  obtain ⟨Q,hq⟩ := exists_weakHighDividedLift A hs (by omega : 2 ≤ s+3) hM
  obtain ⟨G,hG⟩ := exists_weakHighGradientLift A hs (by omega : 2 ≤ s+2) hm'
  obtain ⟨V,r,hr,hAnal,hZero,hDer,hhi,hAf⟩ :=
    exists_analyticHighAffinePairing hg chart D hk hmin hint hM ξ
  obtain ⟨V₀,_,_,t,ht₀,_,_,_,hLoc,hAf₀⟩ :=
    hg.exists_highSobolevTaylor_with_affinePairing chart D hv hk hmin hint hm ξ
  obtain ⟨ε,hε,hId⟩ := hg.exists_weakHigh_physical_pairing_of_mixed chart D hU h0 hv hk₂ hk hmin hint hm
  let L := sharpChartInputCLM D hs e hM hM' Q G
  let P := (ContinuousLinearMap.fst ℝ _ _ : SharpFields A k n s →L[ℝ] _)
  let K₀ := ((weakTranslationInputCLM D hs e hm).prod (upperFluxInputCLM D hs e hm')).comp P
  let K := L.prod K₀
  obtain ⟨M,hM₀,hNorm⟩ := exists_mixedBounds_sharpFields_map K
  let X {R : ℝ} (T : SimonWeakTranslationTrial A k n (s+3) R) := K ∘ sharpFields T

  let δ : ℝ≥0 := ⟨min ε (min r t / M), (lt_min hε (div_pos (lt_min hr ht₀) hM₀)).le⟩
  have hFlat := analyticFlat_precomp L V hAnal hZero hDer
  refine ⟨V ∘ L,hFlat.1,hFlat.2.1,hFlat.2.2,fun x => hhi (L x),δ,
    lt_min hε (div_pos (lt_min hr ht₀) hM₀),?_⟩
  as_aux_lemma =>
    intro α R T hsmall
    let B := (T.mixedSeminorm α).toNNReal
    have he : (B : ℝ≥0∞) = T.mixedSeminorm α := ENNReal.coe_toNNReal (hsmall.trans ENNReal.coe_lt_top).ne
    have hbδ : B < δ := ENNReal.coe_lt_coe.mp (he.trans_lt hsmall)
    have hsml : (B : ℝ) < min ε (min r t / M) := hbδ
    have small : M*(B:ℝ) < min r t := (mul_comm _ _).trans_lt
      ((lt_div_iff₀ hM₀).mp (hsml.trans_le (min_le_right _ _)))
    have zr := small.trans_le (min_le_left _ _)
    have zt := small.trans_le (min_le_right _ _)
    have hb := mul_nonneg hM₀.le B.2
    have bT := (hNorm α T T B 0 he.ge he.ge (by rw [T.mixedDifference_self]; simp)).1
    let z (W : SimonWeakTranslationTrial A k n (s+3) R) (p : Point n) := (X W p).1.1
    let y (W : SimonWeakTranslationTrial A k n (s+3) R) (p : Point n) := (X W p).1.2
    intro p hp
    let z₀ := D.weakTranslationDivergenceInput hs e hm T.height T.center T.label
    let y₀ := T.upperFluxInput D hs e hm'
    have raw (q : Point n) (hq' : q ∈ cylinder n R) : (X T q).2 = (z₀ q,y₀ q) :=
      Prod.ext (weakTranslationDivergenceInput_eq_clm D hs e hm _ _ _ hq' T.contDiffOn_divided).symm
        (upperFluxInput_eq_clm T D hs e hm' hq').symm
    have pt (q : Point n) (hq' : q ∈ cylinder n R) : ‖X T q‖ ≤ M*(B:ℝ) :=
      norm_le_of_tripleHolder hq' hb bT
    have pl (q : Point n) (hq' : q ∈ cylinder n R) : ‖(z₀ q).1‖ < t ∧ ‖y₀ q‖ < t := by
      have h := (norm_snd_le (X T q)).trans (pt q hq')
      rw [raw q hq'] at h
      exact ⟨(norm_fst_le _).trans_lt (((norm_fst_le _).trans h).trans_lt zt),
        (norm_snd_le _).trans_lt (h.trans_lt zt)⟩
    have pu := (norm_fst_le (X T p)).trans (pt p hp)
    let J i x := simonTranslationCovariantTrialJet A T.center T.label (T.physicalHeight hs ht) p (D.index i) x
    let dJ (j : Fin (n+1)) i x := chartBesselRealJet hm (Nat.cast_nonneg (s+1)) ξ ((z₀ p).2 j i) x
    obtain ⟨h₁,h₂,h₃⟩ :=
      represents_sharp_chart_inputs D hs e hm hm' hM hM' ξ hξ Q G T hp (hq T p hp) (fun j => hG _ _ (T.mixedHessian_gradient_value (by omega) hp j))
    have hZ := T.represents_weakTranslationJetInput hs D e hm ξ hξ hp
    have hY := T.represents_upperFluxInput hs D e hm hm' ξ hξ hp
    have hdir (j : Fin (n+1)) : RepresentsTranslationJet D hm ξ ((z₀ p).2 j) (dJ j) := by
      intro i x hx
      exact ⟨D.angularFluxInputCLM_eval_real hs e hm _ i hx,rfl⟩
    have hz := (norm_fst_le (z T p)).trans_lt (((norm_fst_le (X T p).1).trans pu).trans_lt zr)
    have hy := (norm_snd_le (X T p).1).trans_lt (pu.trans_lt zr)
    have H := hAf (z T p) (y T p) J dJ hz hy
      (fun i x hx => ⟨(h₁ i x hx).1,(h₁ i x hx).2.trans (hZ i x hx).2⟩) h₂
      (fun i x hx => ⟨(h₃ i x hx).1,(h₃ i x hx).2.trans (hY i x hx).2⟩)
    have H₀ := hAf₀ (z₀ p) (y₀ p) J dJ (pl p hp).1 (pl p hp).2 hZ hdir hY
    have hn : ∀ᶠ q in 𝓝 p, q ∈ cylinder n R := (cylinderOpens n R).isOpen.mem_nhds hp
    have hder (j : Fin (n+1)) := D.weakTranslationDivergenceInput_derivative hs e hm
      T.height T.center T.label hp (T.contDiffOn_center.contDiffAt hn) (T.contDiffOn_label.contDiffAt hn)
      T.contDiffOn_divided j
    have hloc := hLoc T.center T.label (T.physicalHeight hs ht) z₀ y₀ p
      (hn.mono (fun q hq' => ⟨(pl q hq').1,T.represents_weakTranslationJetInput hs D e hm ξ hξ hq'⟩))
      (pl p hp).2 hY (hder 0).1 (fun j => (hder j).2)
    refine ⟨weakHigh_value_mem (hhi _), fun η hη => ?_⟩
    exact (H η hη).trans ((H₀ η hη).symm.trans ((hloc η hη).trans
      (hId α T B (hsml.trans_le (min_le_left _ _)) he.ge p hp η hη)))

end
end Schauder.Analyticity
