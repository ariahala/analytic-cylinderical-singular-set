import Schauder.Basic

/-! The regularized maximum used to select a rescaling in Proposition 4.7. -/

namespace Schauder

noncomputable section

/-- Distance to the lateral and top boundaries of the unit cylinder. -/
def exceptionalBoundaryDistance {n : ℕ} (p : Point n) : ℝ :=
  min (1 - p.1) (1 - ‖p.2‖)

theorem exceptionalBoundaryDistance_pos {n : ℕ} {p : Point n} (hp : p ∈ cylinder n 1) :
    0 < exceptionalBoundaryDistance p := by
  exact lt_min (sub_pos.mpr hp.1.2) (sub_pos.mpr (by
    simpa only [Metric.mem_ball, dist_zero_right] using hp.2))

theorem exceptionalBoundaryDistance_le_one {n : ℕ} {p : Point n} (hp : p ∈ cylinder n 1) :
    exceptionalBoundaryDistance p ≤ 1 :=
  (min_le_left _ _).trans (sub_le_self _ hp.1.1.le)

theorem exceptionalBoundaryDistance_lipschitz {n : ℕ} (p q : Point n) :
    |exceptionalBoundaryDistance p - exceptionalBoundaryDistance q| ≤ jointDist p q := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [max_le_iff]
  constructor
  · rw [sub_sub_sub_cancel_left, abs_sub_comm q.1]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [sub_sub_sub_cancel_left, abs_sub_comm ‖q.2‖]
    exact (abs_norm_sub_norm_le _ _).trans (le_add_of_nonneg_left (abs_nonneg _))

/-- The factor multiplying the solution in the regularized supremum. -/
def exceptionalRegularizedWeight {n : ℕ} (α ε : ℝ) (p : Point n) : ℝ :=
  exceptionalBoundaryDistance p ^ (1 + α) / (p.1 + ε) ^ α

/-- Boundedness of `q` gives a finite regularized supremum for every positive
regularization parameter. -/
theorem bddAbove_exceptional_regularized_values {n : ℕ} {α ε B : ℝ} {q : Point n → ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) (hB : 0 ≤ B)
    (hq : ∀ p ∈ cylinder n 1, ‖q p‖ ≤ B) :
    BddAbove (Set.range (fun p : cylinder n 1 => exceptionalRegularizedWeight α ε p.val * ‖q p.val‖)) := by
  refine ⟨B / ε ^ α, ?_⟩
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  have hd := exceptionalBoundaryDistance_pos hp
  have hr := hp.1.1
  have hnum : exceptionalBoundaryDistance p ^ (1 + α) ≤ 1 :=
    Real.rpow_le_one hd.le (exceptionalBoundaryDistance_le_one hp) (by positivity)
  have hden : ε ^ α ≤ (p.1 + ε) ^ α := Real.rpow_le_rpow hε.le (by linarith only [hr]) hα
  calc
    exceptionalRegularizedWeight α ε p * ‖q p‖ ≤ (1 / ε ^ α) * B := by
      apply mul_le_mul _ (hq p hp) (norm_nonneg _) (by positivity)
      exact div_le_div₀ zero_le_one hnum (Real.rpow_pos_of_pos hε _) hden
    _ = B / ε ^ α := by ring

/-- An almost-maximizer of the regularized supremum controls the rescaled
profile on the original cylinder and the two ratios needed for blow-up. -/
theorem exists_exceptional_blowup_point {n : ℕ} {α ε B M : ℝ} {q : Point n → ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) (hB : 0 ≤ B)
    (hq : ∀ p ∈ cylinder n 1, ‖q p‖ ≤ B)
    (hM : ∀ p ∈ cylinder n 1, p.1 * ‖q p‖ ≤ M) :
    let N := sSup (Set.range (fun p : cylinder n 1 => exceptionalRegularizedWeight α ε p.val * ‖q p.val‖))
    0 < N → ∃ p ∈ cylinder n 1,
      0 < ‖q p‖ ∧
      (p.1 / exceptionalBoundaryDistance p) ^ (1 + α) ≤ 2 * M / N ∧
      M * p.1 ^ α / ‖q p‖ ≤ 2 * M / N ∧
      (∀ x ∈ cylinder n 1, exceptionalRegularizedWeight α ε x * ‖q x‖ ≤
        2 * (exceptionalRegularizedWeight α ε p * ‖q p‖)) := by
  classical
  intro N hN
  let S := Set.range (fun p : cylinder n 1 => exceptionalRegularizedWeight α ε p.val * ‖q p.val‖)
  have hS : S.Nonempty := by
    refine ⟨_, ⟨⟨((1 / 2 : ℝ), 0), ?_⟩, rfl⟩⟩
    exact ⟨by constructor <;> norm_num, Metric.mem_ball_self zero_lt_one⟩
  have hNsup : N / 2 < sSup S := by change N / 2 < N; linarith only [hN]
  obtain ⟨_, ⟨⟨p, hp⟩, rfl⟩, hpmax⟩ := exists_lt_of_lt_csSup hS hNsup
  change _ < exceptionalRegularizedWeight α ε p * ‖q p‖ at hpmax
  let d := exceptionalBoundaryDistance p
  have hd : 0 < d := exceptionalBoundaryDistance_pos hp
  have hr : 0 < p.1 := hp.1.1
  have hW : 0 < exceptionalRegularizedWeight α ε p := by
    unfold exceptionalRegularizedWeight
    change 0 < d ^ (1 + α) / (p.1 + ε) ^ α
    positivity
  have ha : 0 < ‖q p‖ := pos_of_mul_pos_right (lt_trans (by positivity) hpmax) hW.le
  have hM₀ : 0 ≤ M := (mul_nonneg hr.le ha.le).trans (hM p hp)
  have hdα : 0 < d ^ (1 + α) := Real.rpow_pos_of_pos hd _
  have hden : 0 < (p.1 + ε) ^ α := Real.rpow_pos_of_pos (add_pos hr hε) _
  have hradα : p.1 ^ α ≤ (p.1 + ε) ^ α :=
    Real.rpow_le_rpow hr.le (le_add_of_nonneg_right hε.le) hα
  have hlarge : N * p.1 ^ α ≤ 2 * d ^ (1 + α) * ‖q p‖ := by
    change _ < (d ^ (1 + α) / (p.1 + ε) ^ α) * ‖q p‖ at hpmax
    rw [div_mul_eq_mul_div] at hpmax
    have h := (lt_div_iff₀ hden).mp hpmax
    have hmono := mul_le_mul_of_nonneg_left hradα (show 0 ≤ N / 2 by positivity)
    nlinarith only [h, hmono]
  refine ⟨p, hp, ha, ?_, ?_, ?_⟩
  · rw [Real.div_rpow hr.le hd.le, Real.rpow_add hr, Real.rpow_one]
    apply (div_le_div_iff₀ hdα hN).mpr
    have h₁ := mul_le_mul_of_nonneg_left hlarge hr.le
    have h₂ := mul_le_mul_of_nonneg_left (hM p hp) (show 0 ≤ 2 * d ^ (1 + α) by positivity)
    nlinarith only [h₁, h₂]
  · apply (div_le_div_iff₀ ha hN).mpr
    have hd₁ : d ^ (1 + α) ≤ 1 :=
      Real.rpow_le_one hd.le (exceptionalBoundaryDistance_le_one hp) (by positivity)
    have h₁ := mul_le_mul_of_nonneg_left hlarge hM₀
    have h₂ := mul_le_mul_of_nonneg_right hd₁ (show 0 ≤ 2 * M * ‖q p‖ by positivity)
    nlinarith only [h₁, h₂]
  · intro x hx
    have hbound := bddAbove_exceptional_regularized_values hα hε hB hq
    have hxN : exceptionalRegularizedWeight α ε x * ‖q x‖ ≤ N :=
      le_csSup hbound ⟨⟨x, hx⟩, rfl⟩
    linarith only [hxN, hpmax]

end

end Schauder
