import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceSobolevProof
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialSourceNorm

/-! # The mixed Hölder difference estimate for the signed high source -/

namespace Schauder.Analyticity

open Metric Module Set
open scoped ENNReal NNReal

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option cleanup.letToHave false in
/-- The signed high source has a radius-uniform quadratic bound and a
mixed Hölder difference bound on smooth admissible trials. The intrinsic
lift agrees with the geometric signed source at each regular base point. -/
theorem HasSimonGaugeModelGeometry.exists_highSourceSobolev_quadratic_and_difference
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    (hk₂ : 2 ≤ k) (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (horder : 2 ≤ s + 1)
    (hm : finrank ℝ (Vec l) < 2 * ((s + 1 : ℕ) : ℝ)) :
    ∃ (V : {R : ℝ} → SimonTranslationTrial A hs k n R → Point n → LinkSobolev A (s + 1))
      (C δ : ℝ≥0), 0 < C ∧ 0 < δ ∧
      (∀ (α : ℝ≥0) {R : ℝ} (T : SimonTranslationTrial A hs k n R),
        T.mixedSeminorm (s + 1) α < (δ : ℝ≥0∞) →
        cylHolder α R (V T) ≤ (C : ℝ≥0∞) * (T.mixedSeminorm (s + 1) α)^2 ∧
        ∀ p ∈ cylinder n R, is_high_link_section A k (V T p) ∧
          (T.label p ∈ U →
            (∀ i x, x ∈ (A.param i).source → 0 < simonAreaFirstJetDensity A v hk i x
              (simonPhysicalFieldJet A T.center T.label T.field p i x)) →
            ∃ he : ∃ z, IsSimonHighEulerRepresentative A hs D v hk T.center T.label T.heightSection p z,
              lowerLinkJet A (Nat.zero_le (s + 1)) (V T p) =
                simonHighSource A hs D v hk T.center T.label T.heightSection p he)) ∧
      (∀ (α : ℝ≥0) {R : ℝ} (T S : SimonTranslationTrial A hs k n R),
        T.mixedSeminorm (s + 1) α < (δ : ℝ≥0∞) → S.mixedSeminorm (s + 1) α < (δ : ℝ≥0∞) →
        cylHolder α R (fun p => V T p - V S p) ≤
          (C : ℝ≥0∞) * (T.mixedSeminorm (s + 1) α + S.mixedSeminorm (s + 1) α) *
            T.mixedDifference S (s + 1) α) := by
  obtain ⟨V, K, hK, radius, hradius, hV, hDiff⟩ :=
    hg.exists_highSourceSobolev_mixedBounds_and_difference_of_TaylorPairing chart D hU h0 hv hk₂ hk
      hmin hint horder hm
  let C : ℝ≥0 := ⟨K + 1, by positivity⟩
  let δ : ℝ≥0 := ⟨radius, hradius.le⟩
  have hC : 0 < C := by change 0 < K + 1; positivity
  have hKC : K ≤ (C : ℝ) := le_add_of_nonneg_right zero_le_one
  have hBall (α : ℝ≥0) {R : ℝ} (T S : SimonTranslationTrial A hs k n R) (B Δ : ℝ≥0)
      (hB : B < δ) (hT : T.mixedSeminorm (s + 1) α ≤ (B : ℝ≥0∞))
      (hS : S.mixedSeminorm (s + 1) α ≤ (B : ℝ≥0∞)) (hΔ : T.mixedDifference S (s + 1) α ≤ (Δ : ℝ≥0∞)) :
      cylHolder α R (V T) ≤ (C : ℝ≥0∞) * (B : ℝ≥0∞)^2 ∧
      cylHolder α R (fun p => V T p - V S p) ≤ (C : ℝ≥0∞) * (B : ℝ≥0∞) * (Δ : ℝ≥0∞) := by
    constructor
    · refine ((hV α T B hB hT).1).trans ?_
      calc
        _ ≤ ENNReal.ofReal ((C * B^2 : ℝ≥0) : ℝ) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKC (sq_nonneg (B : ℝ)))
        _ = ((C * B^2 : ℝ≥0) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
        _ = _ := by simp
    · refine (hDiff α T S B Δ hB hT hS hΔ).trans ?_
      calc
        _ ≤ ENNReal.ofReal ((C * B * Δ : ℝ≥0) : ℝ) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC B.2) Δ.2)
        _ = ((C * B * Δ : ℝ≥0) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
        _ = _ := by simp
  refine ⟨V, C, δ, hC, hradius, ?_, ?_⟩
  · intro α R T hT
    let B := (T.mixedSeminorm (s + 1) α).toNNReal
    have hB : (B : ℝ≥0∞) = T.mixedSeminorm (s + 1) α :=
      ENNReal.coe_toNNReal (hT.trans ENNReal.coe_lt_top).ne
    have hSmall : B < δ := ENNReal.coe_lt_coe.mp (hB.trans_lt hT)
    have hQ := (SimonTranslationTrial.source_estimates_of_ball_bounds (fun W => V W)
      C δ hC (hBall α) T T hT hT).1
    refine ⟨hQ, ?_⟩
    intro p hp
    obtain ⟨hh, hEq⟩ := (hV α T B hSmall hB.ge).2 p hp
    refine ⟨hh, fun hlabel hReg => ?_⟩
    have he := hg.exists_highEulerRepresentative_of_trial hU hk D T hp hlabel hReg
    refine ⟨he, hEq (fun η _ => ?_) he⟩
    exact hg.highEulerTaylor_eq_combinedChartMoment D hU h0 hv hk₂ hk T hp hlabel
      (fun i x hx => hReg (D.index i) x (closedBall_subset_simonAngularSource D i hx)) η
  · intro α R T S hT hS
    exact (SimonTranslationTrial.source_estimates_of_ball_bounds (fun W => V W)
      C δ hC (hBall α) T S hT hS).2

end
end Schauder.Analyticity
