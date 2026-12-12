import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceIdentification
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceInputs
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceRealization
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceCover

/-! # The translation forcing on compatible angular Sobolev triples -/

namespace Schauder.Analyticity

open BesselPotentialSpace Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal

noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

set_option cleanup.letToHave false
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1300
set_option maxHeartbeats 3600000

/-- The same inverse-Gram Euler map represents the signed geometric translation
source of smooth trials and gives quadratic and two-input bounds for all
compatible Sobolev triples. The Sobolev estimate uses only mixed Hölder norms,
two base derivatives of the low and divided-height fields, and the four
identities for the lifted angular data. -/
theorem HasSimonGaugeModelGeometry.exists_translationSource_sobolevBounds
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k=l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (horder : 2 ≤ s+1) (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ))
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d)) :
    let X := SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1)
    ∃ M : Fin (n+1) → Fin (finrank ℝ (Vec d)) → X → ℝ,
      let V := fun Z => simonTranslationDivergenceGram A hs hl hc
        (fun i => simonScaledEulerFlux (k-1) (fun j => M j i) (fun _ => 0) Z)
      ∃ K ≥ (0:ℝ), ∃ δ > (0:ℝ), ∃ η > (0:ℝ),
      (∀ j i, AnalyticOnNhd ℝ (M j i) (ball 0 η) ∧ M j i 0 = 0 ∧ fderiv ℝ (M j i) 0 = 0) ∧
      (∀ {R : ℝ} (T : SimonTranslationTrial A hs k n R),
        (∀ p ∈ cylinder n R, ‖T.jetInput D e hm p‖ < η) →
        ∀ p ∈ cylinder n R, simonTranslationSource A hs D v hk hl hc T.center T.label T.field p =
          V (T.jetInput D e hm p,T.baseInput D e hm p)) ∧
      ∀ (α : ℝ≥0) (R : ℝ) (B Δ : ℝ≥0), (B : ℝ) < δ → ∀
      (zH : Bool → Point n → LinkSobolev A (s+1)) (z₀ : Bool → Point n → Vec d)
      (z₁ : Bool → Point n → ↥(linkDegreeOneSubspace A k))
      (U₁ : Bool → Point n → LinkTensorSobolev A 1 (s+1))
      (M₁ : Bool → Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 (s+1)))
      (H : Bool → Point n → LinkTensorSobolev A 2 (s+1)) (Q : Bool → Point n → LinkSobolev A (s+3))
      (G : Bool → Point n → Fin (n+1) → LinkSobolev A (s+2)),
      (∀ b, cylMinimalXOn A k α 1 (cylinder n R) (zH b) (z₀ b) (z₁ b) (U₁ b) (M₁ b) (H b) ≤ (B : ℝ≥0∞)) →
      cylMinimalXOn A k α 1 (cylinder n R) (zH true - zH false) (z₀ true - z₀ false)
        (z₁ true - z₁ false) (U₁ true - U₁ false) (M₁ true - M₁ false) (H true - H false) ≤ (Δ : ℝ≥0∞) →
      (∀ b, ContDiffOn ℝ 2 (z₀ b) (cylinder n R)) →
      (∀ b, ContDiffOn ℝ 2 (z₁ b) (cylinder n R)) →
      (∀ b, ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH b p) (cylinder n R)) →
      (∀ b, ∀ p ∈ cylinder n R,
        lowerLinkSobolevCLM A (show s+1 ≤ s+3 by omega) (Q b p) = p.1⁻¹ • zH b p) →
      (∀ b, ∀ p ∈ cylinder n R, H b p = linkTensorDerivativeCLM A hs 2 (s+1) (Q b p) +
        metricLinkTensorCLM A hs (s+1) (dirDeriv (radialDir n) (zH b) p)) →
      (∀ b, ∀ p ∈ cylinder n R, ∀ j, lowerLinkSobolevCLM A (show s+1 ≤ s+2 by omega) (G b p j) =
        rCylGradient (fun y => y.1⁻¹ • zH b y) p j) →
      (∀ b, ∀ p ∈ cylinder n R, ∀ j, M₁ b p j = linkTensorDerivativeCLM A hs 1 (s+1) (G b p j)) →
      let Z (b : Bool) (p : Point n) :=
        (D.translationDivergenceJetInput hs e hm (z₀ b) (z₁ b) (Q b) (G b) p,
          D.translationDivergenceBaseInput hs e hm (zH b) (z₀ b) (z₁ b) (G b) p)
      cylHolder α R (fun p => V (Z true p)) ≤ ENNReal.ofReal (K*(B:ℝ)^2) ∧
        cylHolder α R (fun p => V (Z true p) - V (Z false p)) ≤ ENNReal.ofReal (K*(B:ℝ)*(Δ:ℝ)) := by
  intro X
  obtain ⟨ξ,hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  obtain ⟨r,F,hr,hF,heval⟩ := hg.exists_translationSourceAreaLift_on_cover chart D hk hc.1 hint (s+1) hm
  obtain ⟨M,C,hC,t,ht,hA,hM,hV⟩ := exists_simonTranslationDivergenceVector_estimate D hs hl hc
    v hk hm ξ hr F hF heval
  obtain ⟨η,hη,hid⟩ := hg.exists_translationSource_eq_gramEuler hU h₀ hv D chart hk hl hc hm ξ hr F
    hF heval M ht hA hM
  obtain ⟨L,hL,hInput⟩ := D.exists_mixedBounds_divergenceInputs hs horder e hm
  refine ⟨M,C*L^2,mul_nonneg hC (sq_nonneg L),min t η / L,div_pos (lt_min ht hη) hL,
    min t η,lt_min ht hη,?_,?_,?_⟩
  · exact fun j i => ⟨((hA j i).1).mono (ball_subset_ball (min_le_left _ _)),(hA j i).2⟩
  · intro R T hT
    exact hid T (T.jetInput D e hm) (T.baseInput D e hm)
      (fun p hp => (hT p hp).trans_le (min_le_right _ _))
      (fun _ hp => T.represents_jetInput D e hm ξ hξ hp)
      (fun _ hp j => T.jetInput_derivative D e hm hp j)
  · intro α R B Δ hB zH z₀ z₁ U₁ M₁ H Q G hX hΔ h₃ h₄ hq hQ hH hG hM₁ Z
    obtain ⟨hZ,hd⟩ := hInput α R B Δ zH z₀ z₁ U₁ M₁ H Q G hX hΔ h₃ h₄ hq hQ hH hG hM₁
    have hsmall : L*(B:ℝ) < t := (mul_comm L _).trans_lt
      (((lt_div_iff₀ hL).mp hB).trans_le (min_le_left _ _))
    obtain ⟨hsize,hdiff⟩ := hV α R (L*(B:ℝ)) (L*(Δ:ℝ)) (Z true) (Z false)
      (mul_nonneg hL.le B.2) hsmall (mul_nonneg hL.le Δ.2) (hZ true) (hZ false) hd
    exact ⟨hsize.trans_eq (congrArg ENNReal.ofReal (by ring)),
      hdiff.trans_eq (congrArg ENNReal.ofReal (by ring))⟩

end
end Schauder.Analyticity
