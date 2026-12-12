import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationIdentification
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceCover
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceVector
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialSourceNorm

/-! # The physical translation source for weakly differentiated triples -/

namespace Schauder.Analyticity

open BesselPotentialSpace Metric Module Set
open scoped BesselPotentialSpace ENNReal NNReal

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

open private norm_le_of_tripleHolder from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

set_option cleanup.letToHave false
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 1300
set_option maxHeartbeats 3200000

/-- Two weakly differentiated triples in a common finite mixed ball satisfy the
quadratic and difference estimates for the signed physical translation source. -/
private theorem HasSimonGaugeModelGeometry.exists_weakTranslationSource_mixedBounds
    (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k=l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (hm : (finrank ℝ (Vec l) : ℝ) < 2*((s+1:ℕ):ℝ)) :
    let hTop : (finrank ℝ (Vec l) : ℝ) / 2 + 2 < ((s+3:ℕ):ℝ) := by
      push_cast at hm ⊢
      linarith only [hm]
    ∃ K ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ (α : ℝ≥0) {R : ℝ}
      (T S : SimonWeakTranslationTrial A k n (s+3) R) (B Δ : ℝ≥0), (B : ℝ) < δ →
      T.mixedSeminorm α ≤ (B : ℝ≥0∞) → S.mixedSeminorm α ≤ (B : ℝ≥0∞) →
      T.mixedDifference S α ≤ (Δ : ℝ≥0∞) →
      let Q (W : SimonWeakTranslationTrial A k n (s+3) R) :=
        simonTranslationSource A hs D v hk hl hc W.center W.label (W.physicalHeight hs hTop)
      cylHolder α R (Q T) ≤ ENNReal.ofReal (K * (B:ℝ)^2) ∧
      cylHolder α R (fun p => Q T p - Q S p) ≤ ENNReal.ofReal (K * (B:ℝ) * (Δ:ℝ)) := by
  classical
  intro hTop
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hs k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  obtain ⟨ξ,hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  obtain ⟨r,F,hr,hF,heval⟩ := hg.exists_translationSourceAreaLift_on_cover chart D hk hc.1 hint (s+1) hm
  obtain ⟨M,C,hC,δ,hδ,hA,hM,hV⟩ := exists_simonTranslationDivergenceVector_estimate D hs hl hc
    v hk hm ξ hr F hF heval
  obtain ⟨η,hη,hid⟩ := hg.exists_weakTranslationSource_eq_gramEuler hU h₀ hv D chart hk hl hc hm
    e ξ hξ hr F hF heval M hδ hA hM
  obtain ⟨L,hL,hZ⟩ := D.exists_mixedBounds_weakTranslationDivergenceInput hs e hm
  refine ⟨C*L^2,mul_nonneg hC (sq_nonneg L),min δ η / L,div_pos (lt_min hδ hη) hL,?_⟩
  intro α R T S B Δ hb hT hS hΔ Q
  let Z (W : SimonWeakTranslationTrial A k n (s+3) R) :=
    D.weakTranslationDivergenceInput hs e hm W.height W.center W.label
  let V := fun z => simonTranslationDivergenceGram A hs hl hc
    (fun i => simonScaledEulerFlux (k-1) (fun j => M j i) (fun _ => 0) z)
  have hsmall : L*(B:ℝ) < min δ η := by
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp hb
  have hpos := mul_nonneg hL.le B.2
  let W : Bool → SimonWeakTranslationTrial A k n (s+3) R := fun b => if b then T else S
  have hW (b : Bool) : (W b).mixedSeminorm α ≤ (B : ℝ≥0∞) := by
    cases b
    · exact hS
    · exact hT
  obtain ⟨hWZ,hZd⟩ := hZ α R B Δ
    (fun b => (W b).height) (fun b => (W b).center) (fun b => (W b).label)
    (fun b => (W b).angularGradient) (fun b => (W b).mixedHessian) (fun b => (W b).angularHessian)
    hW hΔ (fun b => (W b).contDiffOn_center) (fun b => (W b).contDiffOn_label)
    (fun b => (W b).contDiffOn_divided)
  have hZT : cylHolder α R (Z T) ≤ ENNReal.ofReal (L*(B:ℝ)) := hWZ true
  have hZS : cylHolder α R (Z S) ≤ ENNReal.ofReal (L*(B:ℝ)) := hWZ false
  have heq (W : SimonWeakTranslationTrial A k n (s+3) R)
      (hW : cylHolder α R (Z W) ≤ ENNReal.ofReal (L*(B:ℝ))) {p : Point n} (hp : p ∈ cylinder n R) :
      Q W p = V (Z W p) :=
    hid W (fun q hq => (norm_fst_le (Z W q)).trans_lt
      ((norm_le_of_tripleHolder hq hpos hW).trans_lt (hsmall.trans_le (min_le_right _ _)))) p hp
  obtain ⟨hsize,hdiff⟩ := hV α R (L*(B:ℝ)) (L*(Δ:ℝ)) (Z T) (Z S) hpos
    (hsmall.trans_le (min_le_left _ _)) (mul_nonneg hL.le Δ.2) hZT hZS hZd
  constructor
  · rw [cylHolder_congr α R (u := Q T) (v := fun p => V (Z T p)) (fun _ hp => heq T hZT hp)]
    exact hsize.trans_eq (congrArg ENNReal.ofReal (by ring))
  · rw [cylHolder_congr α R (u := fun p => Q T p - Q S p)
      (v := fun p => V (Z T p) - V (Z S p))
      (fun _ hp => congrArg₂ (· - ·) (heq T hZT hp) (heq S hZS hp))]
    exact hdiff.trans_eq (congrArg ENNReal.ofReal (by ring))

/-- The translation component of the nonlinear source estimates of Proposition
2.9 at every manuscript angular order, on the original mixed seminorm of
weakly differentiated triples. -/
theorem HasSimonGaugeModelGeometry.exists_weakTranslationSource_quadratic_and_difference
    (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k=l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (hm : (finrank ℝ (Vec l) : ℝ) / 2 + 2 < (s : ℝ)) :
    ∃ C δ : ℝ≥0, 0 < C ∧ 0 < δ ∧ ∀ (α : ℝ≥0) {R : ℝ}
      (T S : SimonWeakTranslationTrial A k n s R),
      T.mixedSeminorm α < (δ : ℝ≥0∞) → S.mixedSeminorm α < (δ : ℝ≥0∞) →
      let Q (W : SimonWeakTranslationTrial A k n s R) :=
        simonTranslationSource A hs D v hk hl hc W.center W.label (W.physicalHeight hs hm)
      cylHolder α R (Q T) ≤ (C : ℝ≥0∞) * (T.mixedSeminorm α)^2 ∧
      cylHolder α R (fun p => Q T p - Q S p) ≤
        (C : ℝ≥0∞) * (T.mixedSeminorm α + S.mixedSeminorm α) * T.mixedDifference S α := by
  have hs₃ : 3 ≤ s := by
    by_contra! he
    have he' : (s : ℝ) ≤ 2 := by exact_mod_cast (show s ≤ 2 by omega)
    have hdim : 0 ≤ (finrank ℝ (Vec l) : ℝ) := by positivity
    linarith only [he',hm,hdim]
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, s = t+3 := ⟨s-3,by omega⟩
  have hm' : (finrank ℝ (Vec l) : ℝ) < 2*((t+1:ℕ):ℝ) := by
    push_cast at hm ⊢
    linarith only [hm]
  obtain ⟨K,hK,r,hr,h⟩ := hg.exists_weakTranslationSource_mixedBounds hU h₀ hv chart D hk hl hc hint hm'
  let C : ℝ≥0 := ⟨K+1,by positivity⟩
  let δ : ℝ≥0 := ⟨r,hr.le⟩
  have hC : 0 < C := by change 0 < K+1; positivity
  have hKC : K ≤ (C : ℝ) := by change K ≤ K+1; linarith
  refine ⟨C,δ,hC,hr,?_⟩
  intro α R T S hT hS Q
  apply source_estimates_of_mixedBallBounds (fun W => W.mixedSeminorm α)
    (fun W W' => W.mixedDifference W' α) (fun W => W.mixedDifference_self α) Q C δ hC _ T S hT hS
  intro W W' B Δ hb hw hw' hd
  obtain ⟨hsize,hdiff⟩ := h α W W' B Δ hb hw hw' hd
  constructor
  · apply hsize.trans
    calc
      _ ≤ ENNReal.ofReal ((C * B^2 : ℝ≥0) : ℝ) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKC (sq_nonneg (B:ℝ)))
      _ = ((C * B^2 : ℝ≥0) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ = _ := by simp
  · apply hdiff.trans
    calc
      _ ≤ ENNReal.ofReal ((C * B * Δ : ℝ≥0) : ℝ) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC B.2) Δ.2)
      _ = ((C * B * Δ : ℝ≥0) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ = _ := by simp

end
end Schauder.Analyticity
