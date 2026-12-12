import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceWeightedGaugeFields
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularRescaling

/-! # The weighted Hölder norm on a physical annular base ball -/

namespace Schauder.Analyticity

open Set Metric
open scoped ENNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- A normalized bound for a weighted slice quantity gives its physical
supremum norm plus its joint Hölder seminorm multiplied by `ρ ^ α`.
Agreement with the rescaled field is required only on the base ball. -/
theorem AnnularBaseHolderBound.physicalBall_norm_le {f : Point n → E} {α M : ℝ}
    (h : AnnularBaseHolderBound f α M) (y₀ : Vec n) {ρ : ℝ} (hρ : 0 < ρ) {u : Point n → E}
    (heq : EqOn f (u ∘ spineRescale y₀ ρ) (ball ((1, 0) : Point n) (1 / 8))) :
    let S := ball ((ρ, y₀) : Point n) (ρ / 8)
    (⨆ x ∈ S, ENNReal.ofReal ‖u x‖) + ENNReal.ofReal (ρ ^ α) *
      (⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal (‖u x - u y‖ / jointDist x y ^ α)) ≤
      ENNReal.ofReal (2 * M) := by
  let B := ball ((1, 0) : Point n) (1 / 8)
  have hM : 0 ≤ M := (norm_nonneg _).trans (h.1 _ (mem_ball_self (by norm_num)))
  have him : spineRescale y₀ ρ '' B = ball ((ρ, y₀) : Point n) (ρ / 8) := by
    simpa only [B, spineRescale, mul_one, smul_zero, add_zero, mul_one_div] using
      image_spineRescale_ball y₀ hρ ((1, 0) : Point n) (1 / 8)
  have hpull (x : Point n) (hx : x ∈ B) : u (spineRescale y₀ ρ x) = f x := (heq hx).symm
  dsimp only
  rw [← him, ← annularSup_spineRescale, ← annularHolderSeminorm_spineRescale y₀ hρ,
    two_mul, ENNReal.ofReal_add hM hM]
  apply add_le_add
  · refine iSup_le fun x ↦ iSup_le fun hx ↦ ENNReal.ofReal_le_ofReal ?_
    rw [hpull x hx]
    exact h.1 x hx
  · refine iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦
      ENNReal.ofReal_le_ofReal ?_
    have hd : 0 ≤ jointDist x y := add_nonneg (abs_nonneg _) (norm_nonneg _)
    apply div_le_of_le_mul₀ (Real.rpow_nonneg hd α) hM
    rw [hpull x hx, hpull y hy]
    exact h.2 x hx y hy

end Schauder.Analyticity
