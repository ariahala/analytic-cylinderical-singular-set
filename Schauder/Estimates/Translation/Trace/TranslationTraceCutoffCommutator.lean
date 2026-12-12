import Schauder.Estimates.Translation.Trace.TraceLiftingIdentities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Schauder

open MeasureTheory Set

/-- The error from differentiating a spine cutoff is bounded by a constant
times `ε ^ (k - 1)` on the radial strip where the cutoff changes. -/
theorem norm_translation_trace_cutoff_commutator_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (M A D B₁ B₂ : ℝ)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hD : 0 ≤ D) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (u : ℝ → E) (φ ψ c₁ c₂ : ℝ → ℝ)
    (hcu : ContinuousOn u (Icc ε (2 * ε)))
    (hcφ : ContinuousOn φ (Icc ε (2 * ε)))
    (hcψ : ContinuousOn ψ (Icc ε (2 * ε)))
    (hc₁ : ContinuousOn c₁ (Icc ε (2 * ε)))
    (hc₂ : ContinuousOn c₂ (Icc ε (2 * ε)))
    (hu : ∀ r ∈ Icc ε (2 * ε), ‖u r‖ ≤ M * r)
    (hφ : ∀ r ∈ Icc ε (2 * ε), |φ r| ≤ A)
    (hψ : ∀ r ∈ Icc ε (2 * ε), |ψ r| ≤ D)
    (h₁ : ∀ r ∈ Icc ε (2 * ε), |c₁ r| ≤ B₁)
    (h₂ : ∀ r ∈ Icc ε (2 * ε), |c₂ r| ≤ B₂) :
    ‖∫ r in ε..2 * ε,
        (r ^ (k - 1) * ((ε⁻¹) ^ 2 * c₂ r * φ r + 2 * ε⁻¹ * c₁ r * ψ r) +
          ((k : ℝ) - 1) * r ^ (k - 2) * ε⁻¹ * c₁ r * φ r) • u r‖ ≤
      (2 : ℝ) ^ k * M * (A * B₂ + 2 * D * B₁ + (k : ℝ) * A * B₁) *
        ε ^ (k - 1) := by
  let Q : ℝ → ℝ := fun r =>
    r ^ (k - 1) * ((ε⁻¹) ^ 2 * c₂ r * φ r + 2 * ε⁻¹ * c₁ r * ψ r) +
      ((k : ℝ) - 1) * r ^ (k - 2) * ε⁻¹ * c₁ r * φ r
  let P : ℝ := (2 : ℝ) ^ k * ε ^ (k - 2)
  let C : ℝ := M * (P * (A * B₂) + P * (2 * (D * B₁)) + P * ((k : ℝ) * (A * B₁)))
  change ‖∫ r in ε..2 * ε, Q r • u r‖ ≤ _
  have hab : ε ≤ 2 * ε := by linarith only [hε]
  have hlen : 2 * ε - ε = ε := by ring
  have hQ : ContinuousOn Q (Icc ε (2 * ε)) := by
    have hid : ContinuousOn (fun r : ℝ => r) (Icc ε (2 * ε)) :=
      continuous_id.continuousOn
    dsimp only [Q]
    exact ((hid.pow (k - 1)).mul
      (((continuousOn_const.mul hc₂).mul hcφ).add
        ((continuousOn_const.mul hc₁).mul hcψ))).add
      ((((continuousOn_const.mul (hid.pow (k - 2))).mul continuousOn_const).mul hc₁).mul
        hcφ)
  have hint : IntervalIntegrable (fun r => Q r • u r) volume ε (2 * ε) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hQ.smul hcu
  have hinv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  have hone : 1 ≤ ε⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hε).2 (by simpa only [one_mul] using hε₁)
  have hinv_sq : ε⁻¹ ≤ (ε⁻¹) ^ 2 := by
    simpa only [one_mul, sq] using mul_le_mul_of_nonneg_right hone hinv
  have hk₁ : k - 1 + 1 = k := by omega
  have hk₂ : k - 2 + 1 = k - 1 := by omega
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_sub : 0 ≤ (k : ℝ) - 1 := by linarith only [hk']
  have hεpow : ε ^ k * (ε⁻¹) ^ 2 = ε ^ (k - 2) := by
    calc
      ε ^ k * (ε⁻¹) ^ 2 = (ε ^ (k - 2) * ε ^ 2) * (ε⁻¹) ^ 2 := by
        rw [← pow_add, show k - 2 + 2 = k by omega]
      _ = ε ^ (k - 2) := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, mul_one]
  have hεpow' : ε ^ (k - 1) * ε⁻¹ = ε ^ (k - 2) := by
    calc
      ε ^ (k - 1) * ε⁻¹ = (ε ^ (k - 2) * ε) * ε⁻¹ := by
        rw [← pow_succ, hk₂]
      _ = ε ^ (k - 2) := by rw [mul_assoc, mul_inv_cancel₀ hε.ne', mul_one]
  have hpow₂ : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := by
    calc
      (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - 1) * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ (k - 1) * 2 :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ k := by rw [← pow_succ, hk₁]
  have hbound (r : ℝ) (hr : r ∈ Icc ε (2 * ε)) : ‖Q r • u r‖ ≤ C := by
    have hr₀ : 0 ≤ r := hε.le.trans hr.1
    have hR₂ : r ^ k * (ε⁻¹) ^ 2 ≤ P := by
      calc
        r ^ k * (ε⁻¹) ^ 2 ≤ (2 * ε) ^ k * (ε⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀ hr.2 k) (sq_nonneg _)
        _ = P := by rw [mul_pow, mul_assoc, hεpow]
    have hR₁ : r ^ k * ε⁻¹ ≤ P :=
      (mul_le_mul_of_nonneg_left hinv_sq (pow_nonneg hr₀ _)).trans hR₂
    have hR₀ : r ^ (k - 1) * ε⁻¹ ≤ P := by
      calc
        r ^ (k - 1) * ε⁻¹ ≤ (2 * ε) ^ (k - 1) * ε⁻¹ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀ hr.2 (k - 1)) hinv
        _ = (2 : ℝ) ^ (k - 1) * ε ^ (k - 2) := by
          rw [mul_pow, mul_assoc, hεpow']
        _ ≤ P := mul_le_mul_of_nonneg_right hpow₂ (pow_nonneg hε.le _)
    have hdata₂ : |c₂ r| * |φ r| ≤ A * B₂ := by
      rw [mul_comm A B₂]
      exact mul_le_mul (h₂ r hr) (hφ r hr) (abs_nonneg _) hB₂
    have hdataψ : |c₁ r| * |ψ r| ≤ D * B₁ := by
      rw [mul_comm D B₁]
      exact mul_le_mul (h₁ r hr) (hψ r hr) (abs_nonneg _) hB₁
    have hdataφ : |c₁ r| * |φ r| ≤ A * B₁ := by
      rw [mul_comm A B₁]
      exact mul_le_mul (h₁ r hr) (hφ r hr) (abs_nonneg _) hB₁
    have hdata₀ : ((k : ℝ) - 1) * (|c₁ r| * |φ r|) ≤ (k : ℝ) * (A * B₁) :=
      mul_le_mul (sub_le_self _ zero_le_one) hdataφ (by positivity) (by positivity)
    let a : ℝ := r ^ (k - 1) * ((ε⁻¹) ^ 2 * c₂ r * φ r)
    let b : ℝ := r ^ (k - 1) * (2 * ε⁻¹ * c₁ r * ψ r)
    let c : ℝ := ((k : ℝ) - 1) * r ^ (k - 2) * ε⁻¹ * c₁ r * φ r
    have hsplit : Q r = a + b + c := by
      dsimp only [Q, a, b, c]
      rw [mul_add]
    have habs : |Q r| ≤ |a| + |b| + |c| := by
      rw [hsplit]
      exact (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
    have hrad₁ : r ^ k = r ^ (k - 1) * r := by rw [← pow_succ, hk₁]
    have hrad₀ : r ^ (k - 1) = r ^ (k - 2) * r := by rw [← pow_succ, hk₂]
    calc
      ‖Q r • u r‖ = |Q r| * ‖u r‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|a| + |b| + |c|) * (M * r) :=
        mul_le_mul habs (hu r hr) (norm_nonneg _) (by positivity)
      _ = M * ((r ^ k * (ε⁻¹) ^ 2) * (|c₂ r| * |φ r|) +
          (r ^ k * ε⁻¹) * (2 * (|c₁ r| * |ψ r|)) +
          (r ^ (k - 1) * ε⁻¹) * (((k : ℝ) - 1) * (|c₁ r| * |φ r|))) := by
        dsimp only [a, b, c]
        simp only [abs_mul, abs_of_nonneg (pow_nonneg hr₀ _),
          abs_of_nonneg (sq_nonneg ε⁻¹), abs_of_nonneg hinv, abs_of_nonneg hk_sub,
          abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        rw [hrad₀, hrad₁, hrad₀]
        ring
      _ ≤ C := by
        have hP : 0 ≤ P := by dsimp only [P]; positivity
        exact mul_le_mul_of_nonneg_left
          (add_le_add
            (add_le_add
              (mul_le_mul hR₂ hdata₂ (by positivity) hP)
              (mul_le_mul hR₁
                (mul_le_mul_of_nonneg_left hdataψ (by norm_num)) (by positivity) hP))
            (mul_le_mul hR₀ hdata₀ (by positivity) hP)) hM
  have hconst : IntervalIntegrable (fun _ : ℝ => C) volume ε (2 * ε) :=
    continuous_const.continuousOn.intervalIntegrable
  calc
    ‖∫ r in ε..2 * ε, Q r • u r‖ ≤ ∫ r in ε..2 * ε, ‖Q r • u r‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _ in ε..2 * ε, C :=
      intervalIntegral.integral_mono_on hab hint.norm hconst hbound
    _ = (2 : ℝ) ^ k * M * (A * B₂ + 2 * D * B₁ + (k : ℝ) * A * B₁) *
        ε ^ (k - 1) := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul, ← hk₂, pow_succ]
      dsimp only [C, P]
      ring

end Schauder
