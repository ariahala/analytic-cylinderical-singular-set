import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationHighLifts
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPatching

/-!
# Patching the normalized high-mode jets on the full cylinder
-/

namespace Schauder.Analyticity

open Metric Set
open scoped ENNReal NNReal

variable {l d n s : ℕ} {Γ : Set (Vec d)}

/-- Local estimates on the higher Sobolev lifts and the weighted base
Hessian use compatible values on overlaps and give one global estimate. -/
theorem exists_normalized_high_jet_bound_of_localization_cover
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {R S : ℝ} (hRS : R < S) (hd₁ : S - R ≤ 1) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (q : Point n → LinkSobolev A s) (K : ℝ≥0) :
    let d := S - R
    let Loc (ρ : ℝ) (D : Set (Point n)) :=
      ∃ (Q : Point n → LinkSobolev A (s + 2))
        (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
        (∀ p ∈ D, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p)) ∧
        (∀ p ∈ D, agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (G p) (rCylGradient q p)) ∧
        cylScaledHolderOn α ρ D Q + cylScaledHolderOn α ρ D G +
          cylScaledHolderOn α ρ D (rSqCylHessian q) ≤ ENNReal.ofReal ((K : ℝ) * d ^ (α : ℝ))
    (∀ p ∈ cylinder n R, p.1 < d / 8 →
      Loc (d / 2) (spineRescale p.2 (d / 2) '' cylinder n (1 / 2))) →
    (∀ p ∈ cylinder n R, d / 8 ≤ p.1 →
      Loc (d / 16) (spineBaseChart n '' ball ((spineBaseChart n).symm p) (d / 16 * (1 / 16)))) →
    ∃ (Q : Point n → LinkSobolev A (s + 2))
      (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
      (∀ p ∈ cylinder n R, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p)) ∧
      (∀ p ∈ cylinder n R,
        agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (G p) (rCylGradient q p)) ∧
      cylHolder α R Q + cylHolder α R G + cylHolder α R (rSqCylHessian q) ≤
        (4608 : ℝ≥0∞) * (K : ℝ≥0∞) := by
  intro d Loc hNear hFar
  obtain ⟨Q, G, hUnique⟩ := exists_compatible_normalized_high_lifts A hsphere q
  have hLocal {ρ : ℝ} {D : Set (Point n)} (h : Loc ρ D) :
      (∀ p ∈ D, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p)) ∧
      (∀ p ∈ D, agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (G p) (rCylGradient q p)) ∧
      cylScaledHolderOn α ρ D Q + cylScaledHolderOn α ρ D G +
        cylScaledHolderOn α ρ D (rSqCylHessian q) ≤ ENNReal.ofReal ((K : ℝ) * d ^ (α : ℝ)) := by
    obtain ⟨Q', G', hQ', hG', hBound⟩ := h
    obtain ⟨heQ, heG⟩ := hUnique D Q' G' hQ' hG'
    refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
    · rw [heQ hp]
      exact hQ' p hp
    · rw [heG hp]
      exact hG' p hp
    · rw [cylScaledHolderOn_congr α ρ heQ, cylScaledHolderOn_congr α ρ heG]
      exact hBound
  have hAt (p : Point n) (hp : p ∈ cylinder n R) :
      agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p) ∧
      agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (G p) (rCylGradient q p) := by
    have hClose : jointDist p p ≤ d / 512 := by
      simp only [jointDist, sub_self, abs_zero, norm_zero, zero_add]
      exact div_nonneg (sub_nonneg.mpr hRS.le) (by norm_num)
    rcases tangentialLocalization_close_pair_cover hRS hp hp hClose with hN | hF
    · rcases hN with ⟨hpNear, _, hpMem, _⟩
      have h := hLocal (hNear p hp hpNear)
      exact ⟨h.1 p hpMem, h.2.1 p hpMem⟩
    · rcases hF with ⟨hpFar, _, hpBall, _, _, _⟩
      have hpMem : p ∈ spineBaseChart n '' ball ((spineBaseChart n).symm p) (d / 16 * (1 / 16)) :=
        ⟨(spineBaseChart n).symm p, hpBall, (spineBaseChart n).apply_symm_apply p⟩
      have h := hLocal (hFar p hp hpFar)
      exact ⟨h.1 p hpMem, h.2.1 p hpMem⟩
  have hQ : cylHolder α R Q ≤ (1536 : ℝ≥0∞) * (K : ℝ≥0∞) :=
    cylHolder_le_of_tangentialLocalization_cover hRS hd₁ α hα Q K
      (fun p hp hn => (le_self_add.trans le_self_add).trans (hLocal (hNear p hp hn)).2.2)
      (fun p hp hf => (le_self_add.trans le_self_add).trans (hLocal (hFar p hp hf)).2.2)
  have hG : cylHolder α R G ≤ (1536 : ℝ≥0∞) * (K : ℝ≥0∞) :=
    cylHolder_le_of_tangentialLocalization_cover hRS hd₁ α hα G K
      (fun p hp hn => (le_add_self.trans le_self_add).trans (hLocal (hNear p hp hn)).2.2)
      (fun p hp hf => (le_add_self.trans le_self_add).trans (hLocal (hFar p hp hf)).2.2)
  have hH : cylHolder α R (rSqCylHessian q) ≤ (1536 : ℝ≥0∞) * (K : ℝ≥0∞) :=
    cylHolder_le_of_tangentialLocalization_cover hRS hd₁ α hα (rSqCylHessian q) K
      (fun p hp hn => le_add_self.trans (hLocal (hNear p hp hn)).2.2)
      (fun p hp hf => le_add_self.trans (hLocal (hFar p hp hf)).2.2)
  refine ⟨Q, G, fun p hp => (hAt p hp).1, fun p hp => (hAt p hp).2, ?_⟩
  exact (add_le_add (add_le_add hQ hG) hH).trans_eq (by ring)

end Schauder.Analyticity
