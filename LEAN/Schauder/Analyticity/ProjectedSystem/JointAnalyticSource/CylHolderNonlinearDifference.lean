import Schauder.Analysis.Holder.CylinderHolderAlgebra
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationMixedSummands

/-! # A four-point estimate in the cylinder Hölder norm -/

namespace Schauder.Analyticity

open scoped ENNReal NNReal

/-- A two-point Lipschitz bound and a four-point bound for a nonlinear
map give a cylinder Hölder bound for its difference on two fields. -/
theorem cylHolder_comp_sub_comp_le_of_fourPoint {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {K : Set E} (Q : E → F)
    {u v : Point n → E} {α : ℝ≥0} {R B M C D : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (huK : ∀ p ∈ cylinder n R, u p ∈ K) (hvK : ∀ p ∈ cylinder n R, v p ∈ K)
    (hTwo : ∀ a ∈ K, ∀ b ∈ K, ‖Q a - Q b‖ ≤ B * ‖a - b‖)
    (hFour : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, ∀ d ∈ K,
      ‖(Q a - Q b) - (Q c - Q d)‖ ≤ B * ‖(a - b) - (c - d)‖ +
        M * max ‖a - c‖ ‖b - d‖ * ‖c - d‖)
    (hu : cylHolder α R u ≤ ENNReal.ofReal C) (hv : cylHolder α R v ≤ ENNReal.ofReal C)
    (hdiff : cylHolder α R (fun p => u p - v p) ≤ ENNReal.ofReal D) :
    cylHolder α R (fun p => Q (u p) - Q (v p)) ≤ ENNReal.ofReal (2 * B * D + M * C * D) := by
  let C₀ : ℝ≥0 := ⟨C,hC⟩
  let D₀ : ℝ≥0 := ⟨D,hD⟩
  have hu' : cylHolder α R u ≤ (C₀ : ℝ≥0∞) := hu.trans_eq (ENNReal.ofReal_eq_coe_nnreal hC)
  have hv' : cylHolder α R v ≤ (C₀ : ℝ≥0∞) := hv.trans_eq (ENNReal.ofReal_eq_coe_nnreal hC)
  let w (p : Point n) := u p - v p
  have hw' : cylHolder α R w ≤ (D₀ : ℝ≥0∞) := hdiff.trans_eq (ENNReal.ofReal_eq_coe_nnreal hD)
  have hsup : cylSup R w ≤ (D₀ : ℝ≥0∞) := (le_self_add : cylSup R w ≤ cylHolder α R w).trans hw'
  have hsize (p : Point n) (hp : p ∈ cylinder n R) : ‖u p - v p‖ ≤ D := by
    change ‖w p‖ ≤ (D₀ : ℝ)
    exact (norm_le_toReal_cylSup (hsup.trans_lt ENNReal.coe_lt_top) hp).trans
      (by simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hsup)
  let P : ℝ≥0 := ⟨B * D, mul_nonneg hB hD⟩
  let S : ℝ≥0 := ⟨B * D + M * C * D, by positivity⟩
  have h := cylHolder_le_of_pointwise α R (fun p => Q (u p) - Q (v p)) P S
    (fun p hp => (hTwo (u p) (huK p hp) (v p) (hvK p hp)).trans
      (mul_le_mul_of_nonneg_left (hsize p hp) hB)) (by
    intro p hp q hq
    let t := jointDist p q ^ (α : ℝ)
    have ht : 0 ≤ t := Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _
    have hmax : max ‖u p - u q‖ ‖v p - v q‖ ≤ C * t := max_le
      (norm_sub_of_cylHolder_le hu' hp hq) (norm_sub_of_cylHolder_le hv' hp hq)
    have hinc : ‖(u p - v p) - (u q - v q)‖ ≤ D * t := norm_sub_of_cylHolder_le hw' hp hq
    calc
      _ ≤ B * ‖(u p - v p) - (u q - v q)‖ +
          M * max ‖u p - u q‖ ‖v p - v q‖ * ‖u q - v q‖ :=
        hFour (u p) (huK p hp) (v p) (hvK p hp) (u q) (huK q hq) (v q) (hvK q hq)
      _ ≤ B * (D * t) + M * (C * t) * D := add_le_add (mul_le_mul_of_nonneg_left hinc hB)
        (mul_le_mul (mul_le_mul_of_nonneg_left hmax hM) (hsize q hq) (norm_nonneg _)
          (mul_nonneg hM (mul_nonneg hC ht)))
      _ = ((S : ℝ) * t) := by
        change B * (D * t) + M * (C * t) * D = (B * D + M * C * D) * t
        ring)
  refine h.trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  change B * D + (B * D + M * C * D) = _
  ring

end Schauder.Analyticity
