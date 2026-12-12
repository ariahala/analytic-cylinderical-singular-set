import Schauder.Proposition43Proof
import Schauder.Proposition44Proof

/-! Assemble the three weighted block estimates for the harmonic-map model. -/

namespace Schauder

open scoped ENNReal NNReal

open private superlinearIndicialRoot superlinearIndicialRoot_spec
  from Schauder.SuperlinearEstimate

private theorem harmonic_indicial_root_gt_one : 1 < superlinearIndicialRoot 1 4 := by
  let γ := superlinearIndicialRoot 1 4
  change 1 < γ
  have hγ := superlinearIndicialRoot_spec 1 (show (0 : ℝ) < 4 by norm_num)
  have hpos : 0 < γ := hγ.1
  have heq : γ * (γ + 1) = 4 := by
    simpa only [γ, Nat.cast_one] using hγ.2
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ γ + 2 by positivity)
  nlinarith only [heq, hmul]

private theorem radial_sq_smul_degreeOneOp_eq_harmonic_base {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : Point n → E) (p : Point n)
    (hr : p.1 ≠ 0) :
    p.1 ^ 2 • degreeOneOp 1 q p = normalizedSuperlinearBase 1 q p := by
  have hs : p.1 ^ 2 * (2 / p.1) = 2 * p.1 := by field_simp
  unfold degreeOneOp normalizedSuperlinearBase
  simp only [Nat.cast_one, one_add_one_eq_two, smul_add, smul_smul, hs]
  abel

private theorem cylSup_smul_radius_inv {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Point n → E) :
    cylSup 1 (fun p => p.1 • (p.1⁻¹ • h p)) = cylSup 1 h := by
  unfold cylSup
  refine iSup_congr fun p => ?_
  change ENNReal.ofReal ‖p.val.1 • (p.val.1⁻¹ • h p.val)‖ = ENNReal.ofReal ‖h p.val‖
  rw [smul_smul, mul_inv_cancel₀ p.property.1.1.ne', one_smul]

/-- The fixed-domain estimate follows by adjoining the dimension-one
translation estimate to the rotation and high angular block estimates. -/
theorem proposition_6_9_of_remark_8_2 (h82 : remark_8_2)
    (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (hσ₀ : 0 < σ) (hσ₁ : σ < 1) :
    proposition_6_9 n hn σ hσ₀ hσ₁ := by
  intro α hα hασ
  have hα₁R := hασ.trans hσ₁
  have hα₁ : α < 1 := by exact_mod_cast hα₁R
  have hαHigh : (α : ℝ) < min 1 (superlinearIndicialRoot 1 4) :=
    lt_min hα₁R (hα₁R.trans harmonic_indicial_root_gt_one)
  obtain ⟨C₀, hC₀⟩ := h82 n hn α hα hα₁
  obtain ⟨C₁, hC₁⟩ := proposition_4_3_proved 1 n le_rfl hn α hα hα₁
  have hHigh := proposition_4_4_harmonic_proved n hn
  unfold proposition_4_4 at hHigh
  obtain ⟨C_H, hC_H⟩ := hHigh α hα
  refine ⟨C_H + C₀ + C₁, ?_⟩
  intro P h fH A B f0 f1 q hHighEq hAEq hBEq hq hqSup hA hASup hB hBSup Y hY
    hf0Trace hAWeak hBWeak R halfBall anchor
  obtain ⟨hYH0, hf1⟩ := ENNReal.add_lt_top.mp hY
  obtain ⟨hfH, hf0⟩ := ENNReal.add_lt_top.mp hYH0
  obtain ⟨hAEst, hATrace, hARadial, hAHess⟩ :=
    hC₀ 2 (by decide) A f0 hA hASup hf0 hAEq hAWeak hf0Trace
  obtain ⟨hF1Trace, hBEst, hBGrad, hBHess⟩ :=
    hC₁ (Vec 3) B f1 hB hBSup hf1 hBEq hBWeak
  have hNormalized (p : Point n) (hp : p ∈ cylinder n 1) :
      ∃ u : HmSobolev P 6,
        hmLowerJet P (show 4 ≤ 6 by decide) u.val = (q p).val ∧
        has_hm_angular_image P (s := 4) u (normalizedSuperlinearBase 1 q p - fH p) := by
    obtain ⟨u, hu, hEq⟩ := hHighEq p hp
    rw [← radial_sq_smul_degreeOneOp_eq_harmonic_base q p hp.1.1.ne']
    exact ⟨u, hu, hEq⟩
  obtain ⟨Q, G, hQ, hG, hHEst, hHTrace, hHGrad, hHHess⟩ :=
    hC_H P hαHigh q fH (fun _ _ => trivial) hq hqSup hfH hNormalized
  have hAnchorH : cylSup 1 (fun p => p.1 • q p) = cylSup 1 h := cylSup_smul_radius_inv h
  rw [hAnchorH] at hHEst
  have hBudgetH : cylHolder α 1 fH + cylSup 1 h ≤ Y + anchor := by
    exact add_le_add (le_self_add.trans le_self_add) (le_self_add.trans le_self_add)
  have hBudget₀ : cylHolder α 1 f0 + cylSup 1 A ≤ Y + anchor := by
    exact add_le_add (le_add_self.trans le_self_add) (le_add_self.trans le_self_add)
  have hBudget₁ : cylHolder α 1 f1 + cylSup 1 (fun p => p.1 • B p) ≤ Y + anchor := by
    exact add_le_add le_add_self le_add_self
  have hSum := add_le_add
    (add_le_add (hHEst.trans (mul_le_mul_right hBudgetH (C_H : ℝ≥0∞)))
      (hAEst.trans (mul_le_mul_right hBudget₀ (C₀ : ℝ≥0∞))))
    (hBEst.trans (mul_le_mul_right hBudget₁ (C₁ : ℝ≥0∞)))
  refine ⟨Q, G, hQ, hG, ?_, hATrace, hARadial, hAHess, hF1Trace, hBGrad, hBHess,
    ?_, hHGrad, hHHess⟩
  · have hgrad : (fun p : Point n => p.1 • cylGradient B p) = rCylGradient B := rfl
    have hhess : (fun p : Point n => p.1 • weightedHessian B p) = rSqCylHessian B := rfl
    simpa only [R, hgrad, hhess, ENNReal.coe_add, add_mul, ← add_assoc]
      using hSum
  · intro y hy
    obtain ⟨a, b, hQa, hFb, _, hImage, hUnique⟩ := hHTrace y hy
    exact ⟨a, b, hQa, hFb, hImage, fun a' ha' => hUnique a' trivial ha'⟩

end Schauder
