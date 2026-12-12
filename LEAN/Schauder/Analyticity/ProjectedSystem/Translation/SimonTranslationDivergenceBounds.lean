import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceIdentification
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialInputNorm
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceCover

/-! # The quadratic translation forcing in Proposition 2.9 -/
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

/-- On any fixed angular cover the actual translation source is quadratic in the
mixed solution seminorm. Two arbitrary smooth trials in the same ball satisfy
a Lipschitz bound with a constant proportional to the radius of that ball. -/
theorem HasSimonGaugeModelGeometry.exists_translationSource_mixedBounds
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k=l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (horder : 2 ≤ s) (hm : finrank ℝ (Vec l) < 2*(s:ℝ)) :
    ∃ K ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ (α : ℝ≥0) {R : ℝ} (T S : SimonTranslationTrial A hs k n R)
      (B Δ : ℝ≥0), (B : ℝ) < δ →
      T.mixedSeminorm s α ≤ (B : ℝ≥0∞) → S.mixedSeminorm s α ≤ (B : ℝ≥0∞) →
      T.mixedDifference S s α ≤ (Δ : ℝ≥0∞) →
      let Q (V : SimonTranslationTrial A hs k n R) := simonTranslationSource A hs D v hk hl hc V.center V.label V.field
      cylHolder α R (Q T) ≤ ENNReal.ofReal (K * (B:ℝ)^2) ∧
      cylHolder α R (fun p => Q T p - Q S p) ≤ ENNReal.ofReal (K * (B:ℝ) * (Δ:ℝ)) := by
  classical
  cases s with
  | zero => omega
  | succ s =>
    let E := ↥(linkDegreeOneSubspace A k)
    let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hs k
    let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
    obtain ⟨ξ,hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
    obtain ⟨r,F,hr,hF,heval⟩ := hg.exists_translationSourceAreaLift_on_cover chart D hk hc.1 hint (s+1) hm
    obtain ⟨M,C,hC,δ,hδ,hA,hM,hV⟩ := exists_simonTranslationDivergenceVector_estimate D hs hl hc
      v hk hm ξ hr F hF heval
    obtain ⟨η,hη,hid⟩ := hg.exists_translationSource_eq_gramEuler hU h₀ hv D chart hk hl hc hm ξ hr F
      hF heval M hδ hA hM
    obtain ⟨L,hL,hZ⟩ := D.exists_mixedBounds_trialInputs (hs := hs) horder e hm
    refine ⟨C*L^2,mul_nonneg hC (sq_nonneg L),min δ η / L,div_pos (lt_min hδ hη) hL,?_⟩
    intro α R T S B Δ hb hT hS hΔ Q
    let Z (W : SimonTranslationTrial A hs k n R) (p : Point n) := (W.jetInput D e hm p,W.baseInput D e hm p)
    let V := fun z => simonTranslationDivergenceGram A hs hl hc
      (fun i => simonScaledEulerFlux (k-1) (fun j => M j i) (fun _ => 0) z)
    have hsmall : L*(B:ℝ) < min δ η := by
      rw [mul_comm]
      exact (lt_div_iff₀ hL).mp hb
    have hpos := mul_nonneg hL.le B.2
    obtain ⟨hZT,hZS,hZd⟩ := hZ α T S B Δ hT hS hΔ
    have heq (W : SimonTranslationTrial A hs k n R)
        (hW : cylHolder α R (Z W) ≤ ENNReal.ofReal (L*(B:ℝ))) {p : Point n} (hp : p ∈ cylinder n R) :
        Q W p = V (Z W p) := by
      apply hid W (W.jetInput D e hm) (W.baseInput D e hm) _ _ _ p hp
      · intro q hq
        exact (norm_fst_le (Z W q)).trans_lt ((norm_le_of_tripleHolder hq hpos hW).trans_lt
          (hsmall.trans_le (min_le_right _ _)))
      · exact fun _ hq => W.represents_jetInput D e hm ξ hξ hq
      · exact fun _ hq j => W.jetInput_derivative D e hm hq j
    obtain ⟨hsize,hdiff⟩ := hV α R (L*(B:ℝ)) (L*(Δ:ℝ)) (Z T) (Z S) hpos
      (hsmall.trans_le (min_le_left _ _)) (mul_nonneg hL.le Δ.2) hZT hZS hZd
    constructor
    · rw [cylHolder_congr α R (u := Q T) (v := fun p => V (Z T p)) (fun _ hp => heq T hZT hp)]
      exact hsize.trans_eq (congrArg ENNReal.ofReal (by ring))
    · rw [cylHolder_congr α R (u := fun p => Q T p - Q S p)
        (v := fun p => V (Z T p) - V (Z S p)) (fun _ hp => congrArg₂ (· - ·) (heq T hZT hp) (heq S hZS hp))]
      exact hdiff.trans_eq (congrArg ENNReal.ofReal (by ring))

end
end Schauder.Analyticity
