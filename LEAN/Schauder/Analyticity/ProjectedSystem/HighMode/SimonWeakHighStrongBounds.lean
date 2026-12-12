import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighStrongEvaluation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighIdentification

/-! # Radius-uniform physical high estimates from the recovered angular derivatives -/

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

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 3200000
set_option maxRecDepth 1800
set_option cleanup.letToHave false

private theorem holder_fst {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ≥0) (R : ℝ) (z : Point n → X × Y) :
    cylHolder α R (fun p => (z p).1) ≤ cylHolder α R z :=
  cylHolder_comp_contraction_le (ContinuousLinearMap.fst ℝ X Y) (ContinuousLinearMap.norm_fst_le _ _ _) α R z

private theorem holder_snd {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ≥0) (R : ℝ) (z : Point n → X × Y) :
    cylHolder α R (fun p => (z p).2) ≤ cylHolder α R z :=
  cylHolder_comp_contraction_le (ContinuousLinearMap.snd ℝ X Y) (ContinuousLinearMap.norm_snd_le _ _ _) α R z

/-- The same-order physical high-source estimates once the two bounded
angular lift operators have been constructed and identified after lowering. -/
private theorem weakHighSource_fullOrder_of_angular_lifts
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    (hk₂ : 2 ≤ k) (hk : k = l+1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ))
    (Q : HigherQ A s) (G : HigherG A s)
    (hq : ∀ {R} (T : SimonWeakTranslationTrial A k n (s+3) R) p, p ∈ cylinder n R →
      lowerLinkSobolevCLM A (show s+3 ≤ s+5 by omega)
        (Q (T.divided p,dirDeriv (radialDir n) T.height p,T.angularHessian p)) = T.divided p)
    (hgrad : ∀ {R} (T : SimonWeakTranslationTrial A k n (s+3) R) p, p ∈ cylinder n R → ∀ j,
      let g := (cylGradient T.height p - radialArrayCLM n _ (T.divided p)) j
      lowerLinkSobolevCLM A (show s+3 ≤ s+4 by omega) (G (g,T.mixedHessian p j)) = g) :
    let ht : (finrank ℝ (Vec l):ℝ)/2+2 < ((s+3:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
    ∃ V : {R : ℝ} → SimonWeakTranslationTrial A k n (s+3) R → Point n → LinkSobolev A (s+3),
      ∃ C ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ (α : ℝ≥0) {R : ℝ}
      (T S : SimonWeakTranslationTrial A k n (s+3) R) (B Δ : ℝ≥0), (B:ℝ) < δ →
      T.mixedSeminorm α ≤ (B:ℝ≥0∞) → S.mixedSeminorm α ≤ (B:ℝ≥0∞) →
      T.mixedDifference S α ≤ (Δ:ℝ≥0∞) →
      cylHolder α R (V T) ≤ ENNReal.ofReal (C*(B:ℝ)^2) ∧
      cylHolder α R (fun p => V T p - V S p) ≤ ENNReal.ofReal (C*(B:ℝ)*(Δ:ℝ)) ∧
      ∀ p ∈ cylinder n R, T.IsPhysicalHighSource hs D v hk ht p (lowerLinkJet A (Nat.zero_le (s+3)) (V T p)) := by
  classical
  intro ht
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hs k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  obtain ⟨ξ,hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  have hm' : finrank ℝ (Vec l) < 2*((s+2:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
  have hM : finrank ℝ (Vec l) < 2*((s+3:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
  have hM' : finrank ℝ (Vec l) < 2*((s+4:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
  obtain ⟨V,C,hC,r,hr,hhi,_,hB,_,hAf⟩ :=
    hg.exists_highSobolevTaylor_with_affinePairing chart D hv hk hmin hint hM ξ
  obtain ⟨V₀,_,_,t,ht₀,_,_,_,hLoc,hAf₀⟩ :=
    hg.exists_highSobolevTaylor_with_affinePairing chart D hv hk hmin hint hm ξ
  obtain ⟨ε,hε,hId⟩ := hg.exists_weakHigh_physical_pairing_of_mixed chart D hU h0 hv hk₂ hk hmin hint hm
  let L := sharpChartInputCLM D hs e hM hM' Q G
  let P := (ContinuousLinearMap.fst ℝ _ _ : SharpFields A k n s →L[ℝ] _)
  let K₀ := ((weakTranslationInputCLM D hs e hm).prod (upperFluxInputCLM D hs e hm')).comp P
  let K := L.prod K₀
  obtain ⟨M,hM₀,hNorm⟩ := exists_mixedBounds_sharpFields_map K
  let X {R : ℝ} (T : SimonWeakTranslationTrial A k n (s+3) R) := K ∘ sharpFields T
  refine ⟨fun T p => V (X T p).1.1 (X T p).1.2,C*M^2,mul_nonneg hC (sq_nonneg M),
    min ε (min r t / M),lt_min hε (div_pos (lt_min hr ht₀) hM₀),?_⟩
  intro α R T S B Δ hsml hT hS hΔ
  have small : M*(B:ℝ) < min r t := (mul_comm _ _).trans_lt
    ((lt_div_iff₀ hM₀).mp (hsml.trans_le (min_le_right _ _)))
  have zr := small.trans_le (min_le_left _ _)
  have zt := small.trans_le (min_le_right _ _)
  have hb := mul_nonneg hM₀.le B.2
  obtain ⟨bT,bS,bd⟩ := hNorm α T S B Δ hT hS hΔ
  let z (W : SimonWeakTranslationTrial A k n (s+3) R) (p : Point n) := (X W p).1.1
  let y (W : SimonWeakTranslationTrial A k n (s+3) R) (p : Point n) := (X W p).1.2
  have get (W : SimonWeakTranslationTrial A k n (s+3) R)
      (h : cylHolder α R (X W) ≤ ENNReal.ofReal (M*(B:ℝ))) := (holder_fst α R (X W)).trans h
  have bzT := (holder_fst α R (fun p => (X T p).1)).trans (get T bT)
  have byT := (holder_snd α R (fun p => (X T p).1)).trans (get T bT)
  have bzS := (holder_fst α R (fun p => (X S p).1)).trans (get S bS)
  have byS := (holder_snd α R (fun p => (X S p).1)).trans (get S bS)
  have gdiff := (holder_fst α R (fun p => X T p - X S p)).trans bd
  have dz := (holder_fst α R (fun p => (X T p - X S p).1)).trans gdiff
  have dy := (holder_snd α R (fun p => (X T p - X S p).1)).trans gdiff
  obtain ⟨a,b⟩ := hB α R (M*(B:ℝ)) (M*(Δ:ℝ)) (z T) (z S) (y T) (y S) hb zr
    (mul_nonneg hM₀.le Δ.2) bzT bzS dz byT byS dy
  refine ⟨a.trans_eq (congrArg ENNReal.ofReal (by ring)), b.trans_eq (congrArg ENNReal.ofReal (by ring)),?_⟩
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
    represents_sharp_chart_inputs D hs e hm hm' hM hM' ξ hξ Q G T hp (hq T p hp) (hgrad T p hp)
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
  refine ⟨weakHigh_value_mem (hhi _ _), fun η hη => ?_⟩
  exact (H η hη).trans ((H₀ η hη).symm.trans ((hloc η hη).trans
    (hId α T B (hsml.trans_le (min_le_left _ _)) hT p hp η hη)))

end
end Schauder.Analyticity
