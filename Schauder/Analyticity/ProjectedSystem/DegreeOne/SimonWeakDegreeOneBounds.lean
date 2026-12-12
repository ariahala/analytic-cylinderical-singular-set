import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonWeakDegreeOneIdentification
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialSourceNorm

/-! # The mixed Hölder bounds for the weak degree-one source -/

namespace Schauder.Analyticity

open Metric Module Set
open scoped ContDiff ENNReal NNReal

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

open private norm_le_of_tripleHolder from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

private theorem cylHolder_neg_eq_weakDegreeOne {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) (R : ℝ) (w : Point n → E) :
    cylHolder α R (fun p => -w p) = cylHolder α R w := by
  simp only [cylHolder, cylSup, norm_neg, neg_sub_neg, norm_sub_rev]

private theorem exists_signedTaylorRemainder_cylHolder_le {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → E} (hF : ContDiffAt ℝ 2 F 0) :
    let rem := fun z => -(F z - F 0 - fderiv ℝ F 0 z)
    ∃ C ≥ 0, ∃ ρ > 0, ∀ {N : ℕ} (α : ℝ≥0) (R B Δ : ℝ) (u w : Point N → X),
      0 ≤ B → B < ρ → 0 ≤ Δ →
      cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R w ≤ ENNReal.ofReal B →
      cylHolder α R (fun p => u p - w p) ≤ ENNReal.ofReal Δ →
      cylHolder α R (fun p => rem (u p)) ≤ ENNReal.ofReal (C * B^2) ∧
      cylHolder α R (fun p => rem (u p) - rem (w p)) ≤ ENNReal.ofReal (C * B * Δ) := by
  intro rem
  obtain ⟨C, hC, ρ, hρ, h⟩ := exists_taylorRemainder_cylHolder_le_of_contDiffAt hF
  refine ⟨3 * C, mul_nonneg (by norm_num) hC, ρ, hρ, ?_⟩
  intro N α R B Δ u w hB hSmall hΔ hu hw hd
  let G (z : X) := F z - F 0 - fderiv ℝ F 0 z
  have hZero : cylHolder α R (fun _ : Point N => (0 : X)) ≤ ENNReal.ofReal B := by
    simp [cylHolder, cylSup]
  have hSize := h α R B B u (fun _ => 0) hB hSmall hB hu hZero (by simpa only [sub_zero] using hu)
  have hDiff := h α R B Δ u w hB hSmall hΔ hu hw hd
  constructor
  · change cylHolder α R (fun p => -G (u p)) ≤ _
    rw [cylHolder_neg_eq_weakDegreeOne]
    simpa only [G, sub_self, map_zero, sub_zero, pow_two, mul_assoc] using hSize
  · change cylHolder α R (fun p => -G (u p) - -G (w p)) ≤ _
    have hSign : (fun p => -G (u p) - -G (w p)) = fun p => -(G (u p) - G (w p)) := by
      funext p
      rw [neg_sub_neg, neg_sub]
    rw [hSign, cylHolder_neg_eq_weakDegreeOne]
    exact hDiff

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxSynthPendingDepth 5 in
set_option synthInstance.maxSize 768 in
set_option cleanup.letToHave false in
private theorem HasSimonGaugeModelGeometry.exists_weakDegreeOneSource_mixedBounds
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    (hk₂ : 2 ≤ k) (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (hm : finrank ℝ (Vec l) < 2 * ((s + 1 : ℕ) : ℝ)) :
    let ht : (finrank ℝ (Vec l) : ℝ) / 2 + 2 < ((s + 3 : ℕ) : ℝ) := by
      have hd := hm
      push_cast at hd ⊢
      linarith only [hd]
    ∃ K ≥ (0 : ℝ), ∃ δ > 0, ∀ (α : ℝ≥0) {R : ℝ}
      (T S : SimonWeakTranslationTrial A k n (s + 3) R) (B Δ : ℝ≥0), (B : ℝ) < δ →
      T.mixedSeminorm α ≤ (B : ℝ≥0∞) → S.mixedSeminorm α ≤ (B : ℝ≥0∞) →
      T.mixedDifference S α ≤ (Δ : ℝ≥0∞) →
      let Q (W : SimonWeakTranslationTrial A k n (s + 3) R) :=
        simonDegreeOneSource A hs D v hk W.center W.label (W.physicalHeight hs ht)
      cylHolder α R (Q T) ≤ ENNReal.ofReal (K * (B : ℝ)^2) ∧
      cylHolder α R (fun p => Q T p - Q S p) ≤ ENNReal.ofReal (K * (B : ℝ) * (Δ : ℝ)) := by
  classical
  intro ht
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hs k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  obtain ⟨ξ, hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  obtain ⟨F, ε, hε, hF, hId⟩ := hg.exists_weakDegreeOneSource_eq_chartTaylorRemainder
    chart D hU h0 hv hk₂ hk hmin hint e hm ξ hξ
  obtain ⟨C, hC, ρ, hρ, hTaylor⟩ := exists_signedTaylorRemainder_cylHolder_le hF
  obtain ⟨L, hL, hZ⟩ := D.exists_mixedBounds_weakTranslationDivergenceInput hs e hm
  let K := C * L^2
  refine ⟨K, mul_nonneg hC (sq_nonneg L),
    min ε ρ / L, div_pos (lt_min hε hρ) hL, ?_⟩
  intro α R T S B Δ hB hT hS hΔ Q
  let Z (W : SimonWeakTranslationTrial A k n (s+3) R) :=
    D.weakTranslationDivergenceInput hs e hm W.height W.center W.label
  let W (b : Bool) : SimonWeakTranslationTrial A k n (s+3) R := if b then T else S
  have hW (b : Bool) : (W b).mixedSeminorm α ≤ (B : ℝ≥0∞) := by
    cases b
    · exact hS
    · exact hT
  obtain ⟨hNorm, hDiff⟩ := hZ α R B Δ
    (fun b => (W b).height) (fun b => (W b).center) (fun b => (W b).label)
    (fun b => (W b).angularGradient) (fun b => (W b).mixedHessian) (fun b => (W b).angularHessian)
    hW hΔ (fun b => (W b).contDiffOn_center) (fun b => (W b).contDiffOn_label)
    (fun b => (W b).contDiffOn_divided)
  have hZT : cylHolder α R (Z T) ≤ ENNReal.ofReal (L * (B : ℝ)) := hNorm true
  have hZS : cylHolder α R (Z S) ≤ ENNReal.ofReal (L * (B : ℝ)) := hNorm false
  have hSmall : L * (B : ℝ) < min ε ρ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp hB
  have hPos := mul_nonneg hL.le B.2
  let rem z := -(F z - F 0 - fderiv ℝ F 0 z)
  have hEq (W : SimonWeakTranslationTrial A k n (s + 3) R)
      (hZ : cylHolder α R (Z W) ≤ ENNReal.ofReal (L * (B : ℝ))) {p : Point n}
      (hp : p ∈ cylinder n R) : Q W p = rem (Z W p) :=
    hId W hp ((norm_fst_le (Z W p)).trans_lt
      ((norm_le_of_tripleHolder hp hPos hZ).trans_lt (hSmall.trans_le (min_le_left _ _))))
  obtain ⟨hSize, hDifference⟩ := hTaylor α R (L * (B : ℝ)) (L * (Δ : ℝ)) (Z T) (Z S) hPos
    (hSmall.trans_le (min_le_right _ _)) (mul_nonneg hL.le Δ.2) hZT hZS hDiff
  constructor
  · rw [cylHolder_congr α R (v := fun p => rem (Z T p)) (fun _ hp => hEq T hZT hp)]
    exact hSize.trans_eq (congrArg ENNReal.ofReal (by dsimp only [K]; ring))
  · rw [cylHolder_congr α R (v := fun p => rem (Z T p) - rem (Z S p))
      (fun p hp => congrArg₂ (· - ·) (hEq T hZT hp) (hEq S hZS hp))]
    exact hDifference.trans_eq (congrArg ENNReal.ofReal (by dsimp only [K]; ring))

set_option maxHeartbeats 1250000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option cleanup.letToHave false in
/-- The signed physical degree-one source has quadratic and two-triple
mixed Hölder bounds at every manuscript Sobolev order, uniformly in the
cylinder radius. The estimates use the original weak mixed seminorm. -/
theorem HasSimonGaugeModelGeometry.exists_weakDegreeOneSource_quadratic_and_difference
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    (hk₂ : 2 ≤ k) (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (hm : (finrank ℝ (Vec l) : ℝ) / 2 + 2 < (s : ℝ)) :
    ∃ C δ : ℝ≥0, 0 < C ∧ 0 < δ ∧ ∀ (α : ℝ≥0) {R : ℝ}
      (T S : SimonWeakTranslationTrial A k n s R),
      T.mixedSeminorm α < (δ : ℝ≥0∞) → S.mixedSeminorm α < (δ : ℝ≥0∞) →
      let Q (W : SimonWeakTranslationTrial A k n s R) :=
        simonDegreeOneSource A hs D v hk W.center W.label (W.physicalHeight hs hm)
      cylHolder α R (Q T) ≤ (C : ℝ≥0∞) * (T.mixedSeminorm α)^2 ∧
      cylHolder α R (fun p => Q T p - Q S p) ≤
        (C : ℝ≥0∞) * (T.mixedSeminorm α + S.mixedSeminorm α) * T.mixedDifference S α := by
  have hs₃ : 3 ≤ s := by
    by_contra! h
    have h' : (s : ℝ) ≤ 2 := by exact_mod_cast (show s ≤ 2 by omega)
    linarith only [hm, h', Nat.cast_nonneg (α := ℝ) (finrank ℝ (Vec l))]
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, s = t + 3 := ⟨s - 3, by omega⟩
  have hm' : (finrank ℝ (Vec l) : ℝ) < 2 * ((t + 1 : ℕ) : ℝ) := by
    push_cast at hm ⊢
    linarith only [hm]
  obtain ⟨K, hK, r, hr, h⟩ := hg.exists_weakDegreeOneSource_mixedBounds
    chart D hU h0 hv hk₂ hk hmin hint hm'
  let C : ℝ≥0 := ⟨K + 1, by positivity⟩
  let δ : ℝ≥0 := ⟨r, hr.le⟩
  have hC : 0 < C := by change 0 < K + 1; positivity
  have hKC : K ≤ (C : ℝ) := le_add_of_nonneg_right zero_le_one
  refine ⟨C, δ, hC, hr, ?_⟩
  intro α R T S hT hS Q
  apply source_estimates_of_mixedBallBounds (fun W => W.mixedSeminorm α)
    (fun W W' => W.mixedDifference W' α) (fun W => W.mixedDifference_self α) Q C δ hC _ T S hT hS
  intro W W' B Δ hB hW hW' hΔ
  obtain ⟨hSize, hDiff⟩ := h α W W' B Δ hB hW hW' hΔ
  constructor
  · refine hSize.trans ?_
    calc
      _ ≤ ENNReal.ofReal ((C * B^2 : ℝ≥0) : ℝ) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKC (sq_nonneg (B : ℝ)))
      _ = ((C * B^2 : ℝ≥0) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ = _ := by simp
  · refine hDiff.trans ?_
    calc
      _ ≤ ENNReal.ofReal ((C * B * Δ : ℝ≥0) : ℝ) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC B.2) Δ.2)
      _ = ((C * B * Δ : ℝ≥0) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ = _ := by simp

end
end Schauder.Analyticity
