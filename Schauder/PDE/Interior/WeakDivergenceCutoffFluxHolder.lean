import Schauder.Basic
import Schauder.PDE.Interior.WeakDivergenceCutoffIdentity

open Set Filter MeasureTheory
open scoped NNReal Interval BigOperators

namespace Schauder

theorem holderWith_cutoff_smul_of_holderOnWith (n m : ℕ) (Ω : Set (Vec n)) (α H K B : ℝ≥0) (χ : Vec n → ℝ) (A : Vec n → Vec m) (hχ : HolderWith H α χ) (hχone : ∀ x ∈ Ω, ‖χ x‖ ≤ 1) (hχzero : ∀ x ∉ Ω, χ x = 0) (hA : HolderOnWith K α A Ω) (hAbound : ∀ x ∈ Ω, ‖A x‖ ≤ (B : ℝ)) : HolderWith (K + H * B) α (fun x => χ x • A x) := by
  intro x y
  suffices h : ‖χ x • A x - χ y • A y‖ ≤
      ((K + H * B : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) by
    simpa only [edist_dist, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg, dist_eq_norm] using
      ENNReal.ofReal_le_ofReal h
  let r : ℝ := dist x y ^ (α : ℝ)
  have hr : 0 ≤ r := by
    exact Real.rpow_nonneg (dist_nonneg) _
  by_cases hx : x ∈ Ω
  · by_cases hy : y ∈ Ω
    · have hdecomp :
          χ x • A x - χ y • A y =
            χ x • (A x - A y) + (χ x - χ y) • A y := by
        rw [smul_sub, sub_smul]
        abel
      have hfirst :
          ‖χ x‖ * ‖A x - A y‖ ≤ (K : ℝ) * r := by
        calc
          ‖χ x‖ * ‖A x - A y‖ ≤ 1 * ((K : ℝ) * r) :=
            mul_le_mul (hχone x hx) (hA.dist_le hx hy)
              (norm_nonneg _) (by norm_num)
          _ = (K : ℝ) * r := by ring
      have hsecond :
          ‖χ x - χ y‖ * ‖A y‖ ≤ (H : ℝ) * r * (B : ℝ) := by
        exact mul_le_mul (hχ.dist_le x y) (hAbound y hy)
          (norm_nonneg _) (by positivity)
      calc
        ‖χ x • A x - χ y • A y‖ =
            ‖χ x • (A x - A y) + (χ x - χ y) • A y‖ :=
          congrArg norm hdecomp
        _ ≤ ‖χ x • (A x - A y)‖ + ‖(χ x - χ y) • A y‖ :=
          norm_add_le _ _
        _ = ‖χ x‖ * ‖A x - A y‖ + ‖χ x - χ y‖ * ‖A y‖ := by
          rw [norm_smul, norm_smul]
        _ ≤ (K : ℝ) * r + (H : ℝ) * r * (B : ℝ) :=
          add_le_add hfirst hsecond
        _ = ((K + H * B : ℝ≥0) : ℝ) * r := by
          push_cast
          ring
    · have hzero : χ y = 0 := hχzero y hy
      have hχbound : ‖χ x‖ ≤ (H : ℝ) * r := by
        simpa [hzero, r] using hχ.dist_le x y
      calc
        ‖χ x • A x - χ y • A y‖ = ‖χ x‖ * ‖A x‖ := by
          simp [hzero, norm_smul]
        _ ≤ (H : ℝ) * r * (B : ℝ) :=
          mul_le_mul hχbound (hAbound x hx) (norm_nonneg (A x))
            (mul_nonneg (NNReal.coe_nonneg H) hr)
        _ ≤ ((K + H * B : ℝ≥0) : ℝ) * r := by
          have hK : 0 ≤ (K : ℝ) * r :=
            mul_nonneg (NNReal.coe_nonneg K) hr
          push_cast
          nlinarith
  · by_cases hy : y ∈ Ω
    · have hzero : χ x = 0 := hχzero x hx
      have hχbound : ‖χ y‖ ≤ (H : ℝ) * r := by
        simpa [hzero, r, dist_comm y x] using hχ.dist_le y x
      calc
        ‖χ x • A x - χ y • A y‖ = ‖χ y‖ * ‖A y‖ := by
          simp [hzero, norm_smul]
        _ ≤ (H : ℝ) * r * (B : ℝ) :=
          mul_le_mul hχbound (hAbound y hy) (norm_nonneg (A y))
            (mul_nonneg (NNReal.coe_nonneg H) hr)
        _ ≤ ((K + H * B : ℝ≥0) : ℝ) * r := by
          have hK : 0 ≤ (K : ℝ) * r :=
            mul_nonneg (NNReal.coe_nonneg K) hr
          push_cast
          nlinarith
    · have hzeroX : χ x = 0 := hχzero x hx
      have hzeroY : χ y = 0 := hχzero y hy
      simp only [hzeroX, hzeroY, zero_smul, sub_self, norm_zero]
      exact mul_nonneg (NNReal.coe_nonneg _) hr

end Schauder
