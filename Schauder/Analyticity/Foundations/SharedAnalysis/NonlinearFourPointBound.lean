import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # The four-point bound for differences of a nonlinear operator -/

namespace Schauder.Analyticity

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bounded Lipschitz differential on a convex set controls the difference
of two increments. The first term uses the difference of the increments.
The second term measures the separation between their endpoints. -/
theorem norm_sub_increment_le_of_lipschitz_fderiv {K : Set E} (hK : Convex ℝ K)
    {Q : E → F} {DQ : E → E →L[ℝ] F} {B M : ℝ} (hM : 0 ≤ M)
    (hDerivative : ∀ a ∈ K, HasFDerivAt Q (DQ a) a)
    (hSmall : ∀ a ∈ K, ‖DQ a‖ ≤ B)
    (hLipschitz : ∀ a ∈ K, ∀ b ∈ K, ‖DQ a - DQ b‖ ≤ M * ‖a - b‖)
    {a b c d : E} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) :
    ‖(Q a - Q b) - (Q c - Q d)‖ ≤
      B * ‖(a - b) - (c - d)‖ + M * max ‖a - c‖ ‖b - d‖ * ‖c - d‖ := by
  let X (t : ℝ) := (1 - t) • b + t • a
  let Y (t : ℝ) := (1 - t) • d + t • c
  let Fdiff (t : ℝ) := Q (X t) - Q (Y t)
  let DF (t : ℝ) := DQ (X t) (a - b) - DQ (Y t) (c - d)
  have hX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : X t ∈ K :=
    hK hb ha (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hY (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Y t ∈ K :=
    hK hd hc (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hline (x y : E) (t : ℝ) :
      HasDerivAt (fun u : ℝ => (1 - u) • y + u • x) (x - y) t := by
    have h₁ := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const y
    have h₂ := (hasDerivAt_id t).smul_const x
    have h := h₁.add h₂
    change HasDerivAt (fun u : ℝ => (1 - u) • y + u • x) ((0 - 1 : ℝ) • y + (1 : ℝ) • x) t at h
    simpa [sub_eq_add_neg, add_comm] using h
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt Fdiff (DF t) (Icc (0 : ℝ) 1) t :=
    (((hDerivative (X t) (hX t ht)).comp_hasDerivAt t (hline a b t)).sub
      ((hDerivative (Y t) (hY t ht)).comp_hasDerivAt t (hline c d t))).hasDerivWithinAt
  have hDistance (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖X t - Y t‖ ≤ max ‖a - c‖ ‖b - d‖ := by
    have hsub : X t - Y t = (1 - t) • (b - d) + t • (a - c) := by
      simp only [X, Y, smul_sub]
      abel
    rw [hsub]
    calc
      _ ≤ ‖(1 - t) • (b - d)‖ + ‖t • (a - c)‖ := norm_add_le _ _
      _ = (1 - t) * ‖b - d‖ + t * ‖a - c‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * max ‖a - c‖ ‖b - d‖ + t * max ‖a - c‖ ‖b - d‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.1)
      _ = _ := by ring
  have hGain (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖DF t‖ ≤ B * ‖(a - b) - (c - d)‖ + M * max ‖a - c‖ ‖b - d‖ * ‖c - d‖ := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hsplit : DF t = DQ (X t) ((a - b) - (c - d)) + (DQ (X t) - DQ (Y t)) (c - d) := by
      simp only [DF, map_sub, sub_apply]
      abel
    rw [hsplit]
    calc
      _ ≤ ‖DQ (X t) ((a - b) - (c - d))‖ + ‖(DQ (X t) - DQ (Y t)) (c - d)‖ := norm_add_le _ _
      _ ≤ ‖DQ (X t)‖ * ‖(a - b) - (c - d)‖ + ‖DQ (X t) - DQ (Y t)‖ * ‖c - d‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (hSmall _ (hX t ht')) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right ((hLipschitz _ (hX t ht') _ (hY t ht')).trans
          (mul_le_mul_of_nonneg_left (hDistance t ht') hM)) (norm_nonneg _))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hF hGain
  have hEnds : Fdiff 1 - Fdiff 0 = (Q a - Q b) - (Q c - Q d) := by
    simp only [Fdiff, X, Y, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero]
    abel
  rwa [hEnds] at h

end Schauder.Analyticity
