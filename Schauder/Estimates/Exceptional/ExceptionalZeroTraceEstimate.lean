import Schauder.Estimates.Exceptional.ExceptionalZeroTraceDecay
import Schauder.Estimates.Exceptional.ExceptionalAnnularPoint

/-! The joint weighted estimate for an exceptional mode with zero source trace. -/

namespace Schauder

open scoped NNReal

/-- Zero-trace forcing controls the value and the first two weighted jets,
including the radial decay of all three quantities. -/
theorem exists_exceptional_zero_trace_jet_bounds (k n : ℕ) (hk : 0 < k) {c : ℝ} (hc : 0 < c)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ {q f : Point n → ℝ} {M : ℝ≥0},
      ContDiffOn ℝ 2 q (cylinder n 1) →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ cylinder n 1, ‖q p‖ ≤ B) →
      (∀ p ∈ cylinder n 1, normalizedSuperlinearBase k q p + c * q p = f p) →
      (∀ p ∈ cylinder n 1, p.1 * ‖q p‖ ≤ M) →
      (∀ p ∈ cylinder n 1, ‖f p‖ ≤ (M : ℝ) * p.1 ^ (α : ℝ)) →
      (∀ p ∈ cylinder n 1, ∀ w ∈ cylinder n 1,
        ‖f p - f w‖ ≤ (M : ℝ) * jointDist p w ^ (α : ℝ)) →
      let Bound := fun H : Point n → ℝ =>
        (∀ p ∈ cylinder n (1 / 2), ‖H p‖ ≤ (↑(C * M) : ℝ) * p.1 ^ (α : ℝ)) ∧
        (∀ p ∈ cylinder n (1 / 2), ∀ w ∈ cylinder n (1 / 2),
          ‖H p - H w‖ ≤ (↑(C * M) : ℝ) * jointDist p w ^ (α : ℝ))
      Bound q ∧ (∀ i, Bound (fun p => p.1 * dirDeriv (coordDir n i) q p)) ∧
        (∀ i j, Bound (fun p => p.1 ^ 2 * dirDeriv (coordDir n i) (dirDeriv (coordDir n j) q) p)) := by
  obtain ⟨A, hA, hdecay⟩ := exists_exceptional_zero_trace_decay n k hk hc hα hα₁
  obtain ⟨B, hjets⟩ := exists_exceptional_zero_trace_point_jets_of_value_bound k n c hα hα₁
  let L : ℝ≥0 := max 1 ⟨A, hA⟩
  have h₁ : (1 : ℝ) ≤ L := le_max_left _ _
  have h₂ : A ≤ (L : ℝ) := le_max_right _ _
  refine ⟨B * L, ?_⟩
  intro q f M hq hbounded hEq hAnchor hf hHolder
  have hM : (M : ℝ) ≤ (↑(L * M) : ℝ) := by
    rw [NNReal.coe_mul]
    exact le_mul_of_one_le_left M.coe_nonneg h₁
  have hq' (p : Point n) (hp : p ∈ cylinder n (7 / 8)) :
      ‖q p‖ ≤ (↑(L * M) : ℝ) * p.1 ^ (α : ℝ) := by
    apply (hdecay hq hbounded hEq hAnchor hf hHolder p hp).trans
    rw [NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ M.coe_nonneg)
      (Real.rpow_nonneg hp.1.1.le _)
  have hf' (p : Point n) (hp : p ∈ cylinder n 1) : ‖f p‖ ≤ (↑(L * M) : ℝ) * p.1 ^ (α : ℝ) :=
    (hf p hp).trans (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hp.1.1.le _))
  have hHolder' (p : Point n) (hp : p ∈ cylinder n 1) (w : Point n) (hw : w ∈ cylinder n 1) :
      ‖f p - f w‖ ≤ (↑(L * M) : ℝ) * jointDist p w ^ (α : ℝ) :=
    (hHolder p hp w hw).trans (mul_le_mul_of_nonneg_right hM
      (Real.rpow_nonneg (by unfold jointDist; positivity) _))
  simpa only [mul_assoc] using hjets (M := L * M) hq hq' hf' hHolder' hEq

end Schauder
