import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceInputs
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceRealization
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialNorm

/-! # Control of the translation chart arrays by the geometric trial seminorm -/
namespace Schauder.Analyticity

open Metric Module Set
open scoped ENNReal NNReal ContDiff
noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1}

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem AnnularChartCover.exists_mixedBounds_trialInputs (D : AnnularChartCover A)
    (horder : 2 ≤ s+1) {b₀ : ℕ} (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    ∃ L : ℝ, 0 < L ∧ ∀ (α : ℝ≥0) {R : ℝ} (T S : SimonTranslationTrial A hs k n R) (B Δ : ℝ≥0),
      T.mixedSeminorm (s+1) α ≤ (B : ℝ≥0∞) → S.mixedSeminorm (s+1) α ≤ (B : ℝ≥0∞) →
      T.mixedDifference S (s+1) α ≤ (Δ : ℝ≥0∞) →
      let Z (V : SimonTranslationTrial A hs k n R) (p : Point n) := (V.jetInput D e hm p,V.baseInput D e hm p)
      (cylHolder α R (Z T) ≤ ENNReal.ofReal (L * (B : ℝ))) ∧
      (cylHolder α R (Z S) ≤ ENNReal.ofReal (L * (B : ℝ))) ∧
      cylHolder α R (fun p => Z T p - Z S p) ≤ ENNReal.ofReal (L * (Δ : ℝ)) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨L,hL,h⟩ := D.exists_mixedBounds_divergenceInputs hs horder e hm
  refine ⟨L,hL,?_⟩
  intro α R T S B Δ hT hS hΔ Z
  let f : Bool → SimonTranslationTrial A hs k n R := fun b => if b then T else S
  have hb : ∀ b, (f b).mixedSeminorm (s+1) α ≤ (B : ℝ≥0∞) := by
    intro b
    cases b
    · exact hS
    · exact hT
  obtain ⟨hbound,hdiff⟩ := h α R B Δ (fun b => (f b).sobolevHeight (s+1)) (fun b => (f b).center)
    (fun b => (f b).label) (fun b => (f b).angularGradient (s+1)) (fun b => (f b).mixedHessian (s+1))
    (fun b => (f b).angularHessian (s+1)) (fun b => (f b).lift (s+3)) (fun b => (f b).weightedGradient (s+2))
    hb hΔ (fun b => (f b).smoothCenter.of_le (by simp)) (fun b => (f b).smoothLabel.of_le (by simp))
    (fun b => ((f b).smooth_divided_sobolevHeight (s+1)).of_le (by simp))
    (fun b _ hp => (f b).lower_lift_eq_divided_sobolevHeight (by omega) hp) (fun _ _ _ => rfl)
    (fun b _ hp j => (f b).lower_weightedGradient_eq_rCylGradient (by omega) hp j) (fun _ _ _ _ => rfl)
  exact ⟨hbound true,hbound false,hdiff⟩

end
end Schauder.Analyticity
