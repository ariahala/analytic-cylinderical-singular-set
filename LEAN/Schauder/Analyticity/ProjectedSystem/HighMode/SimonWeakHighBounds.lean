import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRemainder
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighInputsEvaluation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceSobolevIdentification

/-! # The signed Taylor remainder on the canonical weak chart inputs -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ENNReal InnerProductSpace NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

open private norm_le_of_tripleHolder from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option maxRecDepth 1600
set_option cleanup.letToHave false

/-- At mixed order `s+3`, the canonical charts represent the physical Taylor
density in intrinsic order `s+1`. The two estimates use the eight original
mixed terms and their actual two-trial differences. -/
theorem HasSimonGaugeModelGeometry.exists_weakHighCombinedSobolevRemainder_mixedBounds
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hv : v 0 = 0) (hk : k = l+1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (hm : finrank ℝ (Vec l) < 2*((s+1 : ℕ) : ℝ)) :
    let htop : (finrank ℝ (Vec l) : ℝ)/2+2 < ((s+3 : ℕ) : ℝ) := by push_cast at *; linarith only [hm]
    ∃ V : {R : ℝ} → SimonWeakTranslationTrial A k n (s+3) R → Point n → LinkSobolev A (s+1),
      ∃ C ≥ (0:ℝ), ∃ δ > (0:ℝ),
      (∀ {R : ℝ} (T : SimonWeakTranslationTrial A k n (s+3) R) p,
        is_high_link_section A k (V T p)) ∧
      ∀ (α : ℝ≥0) {R : ℝ} (T S : SimonWeakTranslationTrial A k n (s+3) R) (B Δ : ℝ≥0),
        (B:ℝ) < δ → T.mixedSeminorm α ≤ (B:ℝ≥0∞) → S.mixedSeminorm α ≤ (B:ℝ≥0∞) →
        T.mixedDifference S α ≤ (Δ:ℝ≥0∞) →
        cylHolder α R (V T) ≤ ENNReal.ofReal (C*(B:ℝ)^2) ∧
        cylHolder α R (fun p => V T p - V S p) ≤ ENNReal.ofReal (C*(B:ℝ)*(Δ:ℝ)) ∧
        ∀ p ∈ cylinder n R, ∀ η : SmoothNormalSection A,
          is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
          ⟪lowerLinkJet A (Nat.zero_le (s+1)) (V T p), (smoothLinkSobolev A hs 0 η).val⟫_ℝ =
            -simonHighCombinedChartMoment D v hk T.center T.label (T.physicalHeight hs htop) p η := by
  classical
  intro htop
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hs k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  obtain ⟨ξ,hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  have hm' : finrank ℝ (Vec l) < 2*((s+2 : ℕ) : ℝ) := by
    have hdim := hm
    push_cast at hdim ⊢
    linarith only [hdim]
  obtain ⟨F,C,hC,r,hr,hHigh,_,hBound,hPair⟩ :=
    hg.exists_highSobolevTaylor_of_chartInputs chart D hv hk hmin hint hm ξ
  obtain ⟨L,hL,hZ⟩ := D.exists_mixedBounds_weakTranslationDivergenceInput hs e hm
  obtain ⟨M,hM,hW⟩ := D.exists_mixedBounds_weakUpperFluxInput hs e hm'
  let K := max L M
  have hK : 0 < K := hL.trans_le (le_max_left _ _)
  let Z {R : ℝ} (T : SimonWeakTranslationTrial A k n (s+3) R) :=
    D.weakTranslationDivergenceInput hs e hm T.height T.center T.label
  let W {R : ℝ} (T : SimonWeakTranslationTrial A k n (s+3) R) := T.upperFluxInput D hs e hm'
  refine ⟨fun T p => F (Z T p) (W T p), C*K^2, mul_nonneg hC (sq_nonneg _), r/K,
    div_pos hr hK, fun T p => hHigh _ _, ?_⟩
  intro α R T S B Δ hb hT hS hTS
  let V : Bool → SimonWeakTranslationTrial A k n (s+3) R := fun b => if b then T else S
  have hV (b : Bool) : (V b).mixedSeminorm α ≤ (B:ℝ≥0∞) := by cases b <;> assumption
  obtain ⟨hz,hzd⟩ := hZ α R B Δ (fun b => (V b).height) (fun b => (V b).center) (fun b => (V b).label)
    (fun b => (V b).angularGradient) (fun b => (V b).mixedHessian) (fun b => (V b).angularHessian)
    hV hTS (fun b => (V b).contDiffOn_center) (fun b => (V b).contDiffOn_label)
    (fun b => (V b).contDiffOn_divided)
  obtain ⟨hwT,hwS,hwd⟩ := hW α T S B Δ hT hS hTS
  have up {t : ℝ} (ht : t ≤ K) (x : ℝ≥0) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ht x.2)
  have small : K*(B:ℝ) < r := by rw [mul_comm]; exact (lt_div_iff₀ hK).mp hb
  have posB := mul_nonneg hK.le B.2
  have hzT : cylHolder α R (Z T) ≤ ENNReal.ofReal (K*(B:ℝ)) :=
    (hz true).trans (up (le_max_left _ _) B)
  have hwT' := hwT.trans (up (le_max_right _ _) B)
  obtain ⟨hq,hd⟩ := hBound α R (K*(B:ℝ)) (K*(Δ:ℝ)) (Z T) (Z S) (W T) (W S)
    posB small (mul_nonneg hK.le Δ.2) hzT ((hz false).trans (up (le_max_left _ _) B))
    (hzd.trans (up (le_max_left _ _) Δ)) hwT' (hwS.trans (up (le_max_right _ _) B))
    (hwd.trans (up (le_max_right _ _) Δ))
  refine ⟨hq.trans_eq (congrArg ENNReal.ofReal (by ring)),hd.trans_eq (congrArg ENNReal.ofReal (by ring)),?_⟩
  intro p hp
  have hn := (cylinderOpens n R).isOpen.mem_nhds hp
  have hder (j : Fin (n+1)) := D.weakTranslationDivergenceInput_derivative hs e hm
    T.height T.center T.label hp (T.contDiffOn_center.contDiffAt hn) (T.contDiffOn_label.contDiffAt hn)
    T.contDiffOn_divided j
  apply hPair T.center T.label (T.physicalHeight hs htop) (Z T) (W T) p
  · filter_upwards [hn] with q hq
    exact ⟨(norm_fst_le (Z T q)).trans_lt ((norm_le_of_tripleHolder hq posB hzT).trans_lt small),
      T.represents_weakTranslationJetInput hs D e hm ξ hξ hq⟩
  · exact (norm_le_of_tripleHolder hp posB hwT').trans_lt small
  · exact T.represents_upperFluxInput hs D e hm hm' ξ hξ hp
  · exact (hder 0).1
  · exact fun j => (hder j).2

end
end Schauder.Analyticity
