import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonWeakDegreeOneIdentification
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationBounds
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighSharpInputs

/-! # The analytic low-mode sources on the weak mixed jet -/

namespace Schauder.Analyticity

open Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal

noncomputable section

variable {l d k n t : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

open private SharpFields sharpFields exists_mixedBounds_sharpFields_map
  from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighSharpInputs
open private weakTranslationInputCLM weakTranslationDivergenceInput_eq_clm
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
open private norm_le_of_tripleHolder from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1600
set_option maxHeartbeats 2400000
set_option cleanup.letToHave false

private theorem flat_prod_comp {X Y E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : X →L[ℝ] Y) {V : Y → E} {W : Y → F}
    (aV : AnalyticAt ℝ V 0) (vV : V 0 = 0) (dV : HasFDerivAt (𝕜 := ℝ) V 0 0)
    (aW : AnalyticAt ℝ W 0) (vW : W 0 = 0) (dW : HasFDerivAt (𝕜 := ℝ) W 0 0) :
    let P := fun z => (V (L z),W (L z))
    AnalyticAt ℝ P 0 ∧ P 0 = 0 ∧ fderiv ℝ P 0 = 0 := by
  intro P
  let Q := fun z => (V z,W z)
  have aQ : AnalyticAt ℝ Q 0 := aV.prod aW
  have dQ : HasFDerivAt (𝕜 := ℝ) Q 0 0 := dV.prodMk dW
  have a : AnalyticAt ℝ Q (L 0) := by rw [map_zero]; exact aQ
  have d : HasFDerivAt (𝕜 := ℝ) Q 0 (L 0) := by rw [map_zero]; exact dQ
  refine ⟨a.comp (L.analyticAt 0), ?_, ?_⟩
  · simp only [P, map_zero, vV, vW, Prod.zero_eq_mk]
  · change fderiv ℝ (Q ∘ L) 0 = 0
    simpa only [ContinuousLinearMap.zero_comp] using (d.comp 0 L.hasFDerivAt).fderiv

/-- Translation and degree one are components of one analytic germ in the
normalized mixed jet. Its value and differential vanish at the model, and
on a uniform weak mixed ball it gives both signed physical sources. -/
theorem HasSimonGaugeModelGeometry.exists_analyticMixedLowSource
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U)
    (hv : v 0 = 0) (chart : NormalizedLinkChart A k) (D : AnnularChartCover A)
    (hk : k = l+1) (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (hm : finrank ℝ (Vec l) < 2*((t+1:ℕ):ℝ)) :
    let ht : (finrank ℝ (Vec l) : ℝ) / 2 + 2 < ((t+3:ℕ):ℝ) := by
      push_cast at hm ⊢
      linarith only [hm]
    ∃ (F : SharpFields A k n t → Vec d × ↥(linkDegreeOneSubspace A k)) (δ : ℝ≥0),
      0 < δ ∧ AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧ fderiv ℝ F 0 = 0 ∧
      ∀ (α : ℝ≥0) {R : ℝ} (T : SimonWeakTranslationTrial A k n (t+3) R),
        T.mixedSeminorm α < (δ : ℝ≥0∞) → ∀ p ∈ cylinder n R,
        F (sharpFields T p) =
          (simonTranslationSource A hs D v hk hl hc T.center T.label (T.physicalHeight hs ht) p,
            simonDegreeOneSource A hs D v hk T.center T.label (T.physicalHeight hs ht) p) := by
  classical
  intro ht
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hs k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  obtain ⟨ξ,hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  obtain ⟨r,F,hr,hF,heval⟩ := hg.exists_translationSourceAreaLift_on_cover chart D hk hc.1 hint (t+1) hm
  obtain ⟨M,_,_,ρ,hρ,hM,hRep,_⟩ := exists_simonTranslationDivergenceVector_estimate D hs hl hc
    v hk hm ξ hr F hF heval
  obtain ⟨η,hη,hTrans⟩ := hg.exists_weakTranslationSource_eq_gramEuler hU h₀ hv D chart hk hl hc hm
    e ξ hξ hr F hF heval M hρ hM hRep
  obtain ⟨G,ε,hε,hG,hOne⟩ := hg.exists_weakDegreeOneSource_eq_analyticChartTaylorRemainder
    chart D hU h₀ hv (by omega) hk hc.1 hint e hm ξ hξ
  let L := (weakTranslationInputCLM D hs e hm).comp (ContinuousLinearMap.fst ℝ _ _ :
    SharpFields A k n t →L[ℝ] _)
  let V := fun z => simonTranslationDivergenceGram A hs hl hc
    (fun i => simonScaledEulerFlux (k-1) (fun j => M j i) (fun _ => 0) z)
  let W := fun z => -(G z - G 0 - fderiv ℝ G 0 z)
  obtain ⟨haV,hV₀,hdV⟩ := analytic_flat_simonTestedEulerFlux (simonTranslationDivergenceGram A hs hl hc)
    (k-1) M (fun j i => ⟨(hM j i).1 0 (mem_ball_self hρ), (hM j i).2⟩)
  obtain ⟨haW,hW₀,hdW⟩ := analytic_flat_neg_taylorRemainder hG
  obtain ⟨ha,h₀,h₁⟩ := flat_prod_comp L (V := V) (W := W) haV hV₀ hdV haW hW₀ hdW
  obtain ⟨C,hC,hSize⟩ := exists_mixedBounds_sharpFields_map L
  let δ : ℝ≥0 := ⟨min η ε / C, (div_pos (lt_min hη hε) hC).le⟩
  refine ⟨fun z => (V (L z),W (L z)), δ, div_pos (lt_min hη hε) hC, ha, h₀, h₁, ?_⟩
  intro α R T hT p hp
  let Z := D.weakTranslationDivergenceInput hs e hm T.height T.center T.label
  have heq (q) (hq : q ∈ cylinder n R) : Z q = L (sharpFields T q) :=
    weakTranslationDivergenceInput_eq_clm D hs e hm _ _ _ hq T.contDiffOn_divided
  let B := (T.mixedSeminorm α).toNNReal
  have hB : (B : ℝ≥0∞) = T.mixedSeminorm α := ENNReal.coe_toNNReal (hT.trans ENNReal.coe_lt_top).ne
  have hBδ : B < δ := ENNReal.coe_lt_coe.mp (hB.trans_lt hT)
  have hSmall : C*(B:ℝ) < min η ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp (show (B:ℝ) < min η ε / C from hBδ)
  have hBound := (hSize α T T B 0 hB.ge hB.ge (by simp [T.mixedDifference_self])).1
  have hNorm (q) (hq : q ∈ cylinder n R) : ‖(Z q).1‖ < min η ε := by
    rw [heq q hq]
    exact (norm_fst_le _).trans_lt ((norm_le_of_tripleHolder hq (mul_nonneg hC.le B.2) hBound).trans_lt hSmall)
  change (V (L (sharpFields T p)), W (L (sharpFields T p))) = _
  rw [← heq p hp]
  exact Prod.ext (hTrans T (fun q hq => (hNorm q hq).trans_le (min_le_left _ _)) p hp).symm
    (hOne T hp ((hNorm p hp).trans_le (min_le_right _ _))).symm

end
end Schauder.Analyticity
