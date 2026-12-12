import Schauder.Estimates.Exceptional.ExceptionalBlowupSelection

/-! Selection of a blow-up sequence if the regularized bound fails. -/

namespace Schauder

open Filter Set
open scoped Topology

/-- Failure of the uniform regularized bound yields rescalings whose
domains expand and whose divided sources vanish. `P` records the solution
conditions on each data item and is preserved by selection. -/
theorem exists_exceptional_blowup_sequence {n : ℕ} {D : Type*} {P : D → Prop}
    (q : D → Point n → ℝ) (M : D → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hB : ∀ d, P d → ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ cylinder n 1, ‖q d x‖ ≤ B)
    (hM : ∀ d, P d → ∀ x ∈ cylinder n 1, x.1 * ‖q d x‖ ≤ M d)
    (hbad : ∀ A : ℝ, 0 < A → ∃ d, P d ∧ ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ x ∈ cylinder n 1,
      A * M d < exceptionalRegularizedWeight α ε x * ‖q d x‖) :
    ∃ (d : ℕ → D) (ε : ℕ → ℝ) (p : ℕ → Point n),
      (∀ j, P (d j)) ∧ (∀ j, ε j ∈ Ioo (0 : ℝ) 1) ∧ (∀ j, p j ∈ cylinder n 1) ∧
      (∀ j, 0 < ‖q (d j) (p j)‖) ∧
      (∀ j x, x ∈ cylinder n 1 → exceptionalRegularizedWeight α (ε j) x * ‖q (d j) x‖ ≤
        2 * (exceptionalRegularizedWeight α (ε j) (p j) * ‖q (d j) (p j)‖)) ∧
      Tendsto (fun j => (p j).1 / exceptionalBoundaryDistance (p j)) atTop (𝓝 0) ∧
      Tendsto (fun j => M (d j) * (p j).1 ^ α / ‖q (d j) (p j)‖) atTop (𝓝 0) := by
  classical
  choose d hd ε hε x hx hlarge using fun j : ℕ => hbad ((j : ℝ) + 1) (by positivity)
  let N (j : ℕ) := sSup (range (fun p : cylinder n 1 =>
    exceptionalRegularizedWeight α (ε j) p.val * ‖q (d j) p.val‖))
  have hM₀ (j : ℕ) : 0 ≤ M (d j) :=
    (mul_nonneg (hx j).1.1.le (norm_nonneg _)).trans (hM _ (hd j) _ (hx j))
  have hN (j : ℕ) : ((j : ℝ) + 1) * M (d j) < N j := by
    obtain ⟨B, hB₀, hBq⟩ := hB (d j) (hd j)
    exact (hlarge j).trans_le (le_csSup
      (bddAbove_exceptional_regularized_values hα (hε j).1 hB₀ hBq) ⟨⟨x j, hx j⟩, rfl⟩)
  have hNpos (j : ℕ) : 0 < N j := lt_of_le_of_lt (mul_nonneg (by positivity) (hM₀ j)) (hN j)
  have hsel (j : ℕ) : ∃ p ∈ cylinder n 1, 0 < ‖q (d j) p‖ ∧
      (p.1 / exceptionalBoundaryDistance p) ^ (1 + α) ≤ 2 * M (d j) / N j ∧
      M (d j) * p.1 ^ α / ‖q (d j) p‖ ≤ 2 * M (d j) / N j ∧
      (∀ y ∈ cylinder n 1, exceptionalRegularizedWeight α (ε j) y * ‖q (d j) y‖ ≤
        2 * (exceptionalRegularizedWeight α (ε j) p * ‖q (d j) p‖)) := by
    obtain ⟨B, hB₀, hBq⟩ := hB (d j) (hd j)
    exact exists_exceptional_blowup_point hα (hε j).1 hB₀ hBq (hM (d j) (hd j)) (hNpos j)
  choose p hp hapos hr hf hmax using hsel
  have hsmall (j : ℕ) : 2 * M (d j) / N j ≤ 2 / ((j : ℝ) + 1) := by
    apply (div_le_div_iff₀ (hNpos j) (by positivity)).mpr
    nlinarith only [hN j]
  have hlim : Tendsto (fun j : ℕ => 2 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    have hNat : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hNat).const_mul (2 : ℝ)
  refine ⟨d, ε, p, hd, hε, hp, hapos, hmax, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hlim.eventually_lt_const (Real.rpow_pos_of_pos hδ (1 + α))] with j hj
    have hr₀ : 0 ≤ (p j).1 / exceptionalBoundaryDistance (p j) :=
      div_nonneg (hp j).1.1.le (exceptionalBoundaryDistance_pos (hp j)).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr₀]
    exact (Real.rpow_lt_rpow_iff hr₀ hδ.le (by positivity)).mp
      ((hr j).trans_lt ((hsmall j).trans_lt hj))
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · intro j
      exact div_nonneg (mul_nonneg (hM₀ j) (Real.rpow_nonneg (hp j).1.1.le _)) (hapos j).le
    · intro j
      exact (hf j).trans (hsmall j)

end Schauder
