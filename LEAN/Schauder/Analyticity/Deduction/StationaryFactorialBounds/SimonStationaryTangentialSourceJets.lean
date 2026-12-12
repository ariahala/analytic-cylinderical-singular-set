import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-! # Differences of the chain rule on a fixed Hölder cylinder -/

namespace Schauder.Analyticity

open Metric Set
open scoped BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Q : E → F} {r : ℝ} {u v : E}

/-- Each derivative is Lipschitz in the base field, with its next derivative bound. -/
theorem norm_sub_iteratedFDeriv_le_on_ball (ha : AnalyticOnNhd ℝ Q (ball 0 r))
    (j : ℕ) {M : ℝ} (hM : ∀ w ∈ ball 0 r, ‖iteratedFDeriv ℝ (j+1) Q w‖ ≤ M)
    (hu : u ∈ ball 0 r) (hv : v ∈ ball 0 r) :
    ‖iteratedFDeriv ℝ j Q u - iteratedFDeriv ℝ j Q v‖ ≤ M*‖u-v‖ := by
  apply (convex_ball (0:E) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ hv hu
  · exact fun w hw => (ha.iteratedFDeriv j w hw).differentiableAt
  · intro w hw
    rw [norm_fderiv_iteratedFDeriv]
    exact hM w hw

/-- A signed difference of one multilinear chain-rule term. Its right side contains
only signed differences of the base field and of the displayed input jets. -/
theorem norm_smul_sub_iteratedFDeriv_apply_le (ha : AnalyticOnNhd ℝ Q (ball 0 r))
    (j : ℕ) {B M : ℝ} (hB : ‖iteratedFDeriv ℝ j Q u‖ ≤ B)
    (hM : ∀ w ∈ ball 0 r, ‖iteratedFDeriv ℝ (j+1) Q w‖ ≤ M)
    (hu : u ∈ ball 0 r) (hv : v ∈ ball 0 r) (x y : Fin j → E) (a : ℝ) :
    ‖a • (iteratedFDeriv ℝ j Q u x - iteratedFDeriv ℝ j Q v y)‖ ≤
      M*‖a • (u-v)‖*(∏ i, ‖y i‖) +
      B*(j:ℝ)*(max ‖x‖ ‖y‖)^(j-1)*‖a • (x-y)‖ := by
  let U := iteratedFDeriv ℝ j Q u
  let V := iteratedFDeriv ℝ j Q v
  have hsplit : U x - V y = (U-V) y + (U x - U y) := by
    rw [sub_apply]
    abel
  have hc := norm_sub_iteratedFDeriv_le_on_ball ha j hM hu hv
  have hb : ‖U x - V y‖ ≤
      M*‖u-v‖*(∏ i, ‖y i‖) + B*(j:ℝ)*(max ‖x‖ ‖y‖)^(j-1)*‖x-y‖ := by
    rw [hsplit]
    apply (norm_add_le _ _).trans
    refine add_le_add (((U-V).le_opNorm y).trans (mul_le_mul_of_nonneg_right hc
      (Finset.prod_nonneg fun i _ => norm_nonneg _))) ?_
    have h := U.norm_image_sub_le x y
    rw [Fintype.card_fin] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)) (pow_nonneg
        ((norm_nonneg x).trans (le_max_left _ _)) _)) (norm_nonneg _))
  simp only [norm_smul]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg a)).trans_eq (by ring)

/-- In the one-block term, remove the differential applied to the highest signed
difference. Its coefficient in the original expression is exactly one. The remainder
uses the previous undifferenced jet and the first signed difference of the base. -/
theorem norm_smul_sub_fderiv_apply_sub_linear_le (ha : AnalyticOnNhd ℝ Q (ball 0 r))
    {M : ℝ} (hM : ∀ w ∈ ball 0 r, ‖iteratedFDeriv ℝ 2 Q w‖ ≤ M)
    (hu : u ∈ ball 0 r) (hv : v ∈ ball 0 r) (x y : E) (a : ℝ) :
    ‖a • (fderiv ℝ Q u x - fderiv ℝ Q v y) - fderiv ℝ Q u (a • (x-y))‖ ≤
      M*‖a • (u-v)‖*‖y‖ := by
  have hd (w : E) (hw : w ∈ ball 0 r) : DifferentiableAt ℝ (fderiv ℝ Q) w :=
    (((ha w hw).contDiffAt (n := 2)).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hD (w : E) (hw : w ∈ ball 0 r) : ‖fderiv ℝ (fderiv ℝ Q) w‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hM w hw
  have h := (convex_ball (0:E) r).norm_image_sub_le_of_norm_fderiv_le hd hD hv hu
  have heq : a • (fderiv ℝ Q u x - fderiv ℝ Q v y) - fderiv ℝ Q u (a • (x-y)) =
      a • ((fderiv ℝ Q u - fderiv ℝ Q v) y) := by
    simp only [map_smul, map_sub, ← smul_sub, sub_apply]
    congr 1
    abel
  rw [heq, norm_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left (((fderiv ℝ Q u - fderiv ℝ Q v).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg y))) (norm_nonneg a)).trans_eq (by ring)

end Schauder.Analyticity
