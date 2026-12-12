import Schauder.Estimates.Exceptional.ExceptionalBlowupSelection

/-! Rescaling about the spine in the exceptional-mode blow-up argument. -/

namespace Schauder

/-- The dilation with radius `p.1` centered at the spine point below `p`. -/
noncomputable def exceptionalBlowupMap {n : ℕ} (p x : Point n) : Point n :=
  (p.1 * x.1, p.2 + p.1 • x.2)

@[simp] theorem exceptionalBlowupMap_unit {n : ℕ} (p : Point n) :
    exceptionalBlowupMap p (1, 0) = p := by
  simp [exceptionalBlowupMap]

theorem jointDist_exceptionalBlowupMap {n : ℕ} {p : Point n} (hp : 0 ≤ p.1)
    (x y : Point n) :
    jointDist (exceptionalBlowupMap p x) (exceptionalBlowupMap p y) = p.1 * jointDist x y := by
  unfold jointDist exceptionalBlowupMap
  dsimp only
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← smul_sub, abs_mul,
    abs_of_nonneg hp, norm_smul, Real.norm_of_nonneg hp, mul_add]

/-- A point at scaled distance less than `d(p)/r` from `(1,0)` stays below
the top and inside the lateral boundary. The bound also controls the change
in the boundary distance. -/
theorem exceptionalBlowupMap_mem_cylinder {n : ℕ} {p x : Point n}
    (hp : p ∈ cylinder n 1) (hx : 0 < x.1)
    (h : p.1 * jointDist x (1, 0) < exceptionalBoundaryDistance p) :
    exceptionalBlowupMap p x ∈ cylinder n 1 ∧
    |exceptionalBoundaryDistance (exceptionalBlowupMap p x) - exceptionalBoundaryDistance p| ≤
      p.1 * jointDist x (1, 0) := by
  have hd : |exceptionalBoundaryDistance (exceptionalBlowupMap p x) - exceptionalBoundaryDistance p| ≤
      p.1 * jointDist x (1, 0) := by
    calc
      _ ≤ jointDist (exceptionalBlowupMap p x) p := exceptionalBoundaryDistance_lipschitz _ _
      _ = _ := by
        have hd := jointDist_exceptionalBlowupMap hp.1.1.le x (1, 0)
        simpa only [exceptionalBlowupMap_unit] using hd
  have hpos : 0 < exceptionalBoundaryDistance (exceptionalBlowupMap p x) := by
    have hlow := neg_abs_le (exceptionalBoundaryDistance (exceptionalBlowupMap p x) -
      exceptionalBoundaryDistance p)
    linarith only [h, hd, hlow]
  obtain ⟨htop, hside⟩ := lt_min_iff.mp hpos
  exact ⟨⟨⟨mul_pos hp.1.1 hx, sub_pos.mp htop⟩,
      Metric.mem_ball.mpr (by rw [dist_zero_right]; exact sub_pos.mp hside)⟩, hd⟩

/-- The regularization never enlarges the radial ratio beyond `max 1 R`. -/
theorem exceptionalBlowup_radial_ratio {r R ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    (r * R + ε) / (r + ε) ≤ max 1 R := by
  apply (div_le_iff₀ (add_pos hr hε)).mpr
  rw [mul_add]
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) R) hr.le
  have h₂ := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) R) hε.le
  simpa only [mul_comm r R, one_mul] using add_le_add h₁ h₂

end Schauder
