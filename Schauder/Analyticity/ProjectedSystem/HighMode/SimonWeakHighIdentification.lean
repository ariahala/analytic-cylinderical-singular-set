import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighChartComparison
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighBounds

/-! # The physical identification in the mixed trial ball -/

namespace Schauder.Analyticity
open Metric Module Set
open scoped ENNReal InnerProductSpace NNReal
noncomputable section
variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}
open private norm_le_of_tripleHolder from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2300000
set_option cleanup.letToHave false

/-- In a fixed mixed ball the signed chart moment characterizes the physical
high source at every interior point, including for distributional triples
after passage to their continuous representatives. -/
theorem HasSimonGaugeModelGeometry.exists_weakHigh_physical_pairing_of_mixed
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    (hk₂ : 2 ≤ k) (hk : k = l+1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) :
    let ht : (finrank ℝ (Vec l):ℝ)/2+2 < ((s+3:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
    ∃ ε > (0:ℝ), ∀ (α : ℝ≥0) {R : ℝ} (T : SimonWeakTranslationTrial A k n (s+3) R)
      (B : ℝ≥0), (B:ℝ) < ε → T.mixedSeminorm α ≤ (B:ℝ≥0∞) →
      ∀ p ∈ cylinder n R, ∀ η : SmoothNormalSection A,
        is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
        -simonHighCombinedChartMoment D v hk T.center T.label (T.physicalHeight hs ht) p η =
          ⟪simonWeakScaledHighJacobi A hs (by omega) k T.height p,(smoothLinkSobolev A hs 0 η).val⟫_ℝ -
          T.highEulerTested hs D v hk ht p η := by
  classical
  intro ht
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hs k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  have hm' : finrank ℝ (Vec l) < 2*((s+2:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
  obtain ⟨δ,hδ,h⟩ := hg.exists_weakHigh_physical_pairing chart D hU h0 hv hk₂ hk hmin hint e hm
  obtain ⟨L,hL,hZ⟩ := D.exists_mixedBounds_weakTranslationDivergenceInput hs e hm
  obtain ⟨M,hM,hY⟩ := D.exists_mixedBounds_weakUpperFluxInput hs e hm'
  let K := max L M
  have hK : 0 < K := hL.trans_le (le_max_left _ _)
  refine ⟨δ/K,div_pos hδ hK,?_⟩
  intro α R T B hB hT p hp
  have hsmall : K * (B:ℝ) < δ := (mul_comm _ _).trans_lt ((lt_div_iff₀ hK).mp hB)
  have hzero := T.mixedDifference_self α
  have hY' := (hY α T T B 0 hT hT (by rw [hzero]; simp)).1
  have hZ' := (hZ α R B 0 (fun _ => T.height) (fun _ => T.center) (fun _ => T.label)
    (fun _ => T.angularGradient) (fun _ => T.mixedHessian) (fun _ => T.angularHessian)
    (fun _ => hT) (by change T.mixedDifference T α ≤ _; rw [hzero]; simp)
    (fun _ => T.contDiffOn_center) (fun _ => T.contDiffOn_label) (fun _ => T.contDiffOn_divided)).1 true
  apply h T p hp
  · exact (norm_fst_le _).trans_lt ((norm_le_of_tripleHolder hp (mul_nonneg hL.le B.2) hZ').trans_lt
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) B.2).trans_lt hsmall))
  · exact (norm_le_of_tripleHolder hp (mul_nonneg hM.le B.2) hY').trans_lt
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) B.2).trans_lt hsmall)

omit [CompactSpace Γ] in
private theorem weakHigh_value_mem {q : ℕ} {z : LinkSobolev A q} (hz : is_high_link_section A k z) :
    lowerLinkJet A (Nat.zero_le q) z ∈ simonHighL2Space A k :=
  ⟨by rw [←lowerLinkSobolevCLM_val]; exact (lowerLinkSobolevCLM A _ z).property,
    (simonModel_high_iff_orthogonal A _).mp hz⟩

/-- The signed physical source of an arbitrary weak triple at order s+3 has
a high Sobolev representative at order s+1 with the quadratic and
two-trial bounds. This first identification uses only the base two-jet. -/
theorem HasSimonGaugeModelGeometry.exists_weakHighSource_reducedOrder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    (hk₂ : 2 ≤ k) (hk : k = l+1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) :
    let ht : (finrank ℝ (Vec l):ℝ)/2+2 < ((s+3:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
    ∃ V : {R : ℝ} → SimonWeakTranslationTrial A k n (s+3) R → Point n → LinkSobolev A (s+1),
      ∃ C ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ (α : ℝ≥0) {R : ℝ}
      (T S : SimonWeakTranslationTrial A k n (s+3) R) (B Δ : ℝ≥0), (B:ℝ) < δ →
      T.mixedSeminorm α ≤ (B:ℝ≥0∞) → S.mixedSeminorm α ≤ (B:ℝ≥0∞) →
      T.mixedDifference S α ≤ (Δ:ℝ≥0∞) →
      cylHolder α R (V T) ≤ ENNReal.ofReal (C*(B:ℝ)^2) ∧
      cylHolder α R (fun p => V T p - V S p) ≤ ENNReal.ofReal (C*(B:ℝ)*(Δ:ℝ)) ∧
      ∀ p ∈ cylinder n R, T.IsPhysicalHighSource hs D v hk ht p (lowerLinkJet A (Nat.zero_le (s+1)) (V T p)) := by
  intro ht
  obtain ⟨V,C,hC,r,hr,hHigh,hB⟩ := hg.exists_weakHighCombinedSobolevRemainder_mixedBounds chart D hv hk hmin hint hm
  obtain ⟨ε,hε,hId⟩ := hg.exists_weakHigh_physical_pairing_of_mixed chart D hU h0 hv hk₂ hk hmin hint hm
  refine ⟨V,C,hC,min r ε,lt_min hr hε,?_⟩
  intro α R T S B Δ hsmall hT hS hΔ
  obtain ⟨h,h',hPair⟩ := hB α T S B Δ (hsmall.trans_le (min_le_left _ _)) hT hS hΔ
  exact ⟨h,h',fun p hp => ⟨weakHigh_value_mem (hHigh T p), fun η hη =>
    (hPair p hp η hη).trans (hId α T B (hsmall.trans_le (min_le_right _ _)) hT p hp η hη)⟩⟩

end
end Schauder.Analyticity
