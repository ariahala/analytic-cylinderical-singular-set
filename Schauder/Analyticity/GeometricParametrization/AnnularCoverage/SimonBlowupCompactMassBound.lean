import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonNearbyModelPatchMass

/-! # Uniform compact mass bounds for an arbitrary Simon blow-up sequence -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {D N : ℕ} {M : VarifoldMeasure D}

/-- Along any positive sequence tending to zero, the full lifted blow-ups have
uniformly finite mass on each fixed closed ball in position–matrix space. -/
theorem IsMultiplicityOneStationary.exists_uniform_blowup_closedBall_mass_bound
    (hM : IsMultiplicityOneStationary N M) (p : Vec D) (r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0)) :
    ∃ B : ℕ → ℝ≥0∞, (∀ n, B n ≠ ∞) ∧ ∀ i (n : ℕ),
      blowup N M p (r i) (closedBall 0 ((n : ℝ) + 1)) ≤ B n := by
  let _ : IsLocallyFiniteMeasure (weight M) := hM.1
  suffices h : ∀ n : ℕ, ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ i,
      blowup N M p (r i) (closedBall 0 ((n : ℝ) + 1)) ≤ b by
    choose B hfin hbound using h
    exact ⟨B,hfin,fun i n => hbound n i⟩
  intro n
  let R : ℝ := (n : ℝ) + 2
  have hR : 0 < R := by positivity
  let W (i : ℕ) := weight (blowup N M p (r i)) (ball 0 R)
  have hW (i : ℕ) : W i = (ENNReal.ofReal (r i) ^ N)⁻¹ * weight M (ball p (r i * R)) := by
    simpa only [W, smul_zero, add_zero] using weight_blowup_ball N M p 0 R (hr i)
  have hW_fin (i : ℕ) : W i ≠ ∞ := by
    rw [hW i]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (hr i)).ne'))
      (measure_ball_lt_top.ne)
  have hRlim : Tendsto (fun i => r i * R) atTop (𝓝 0) := by simpa only [zero_mul] using hlim.mul_const R
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hRlim.eventually_lt_const zero_lt_one)
  let C := ENNReal.ofReal (R ^ N * (weight M).real (ball p 1))
  let S := ∑ i ∈ Finset.range J, W i
  have hTail (i : ℕ) (hi : J ≤ i) : W i ≤ C := by
    have hiR : 0 < r i * R := mul_pos (hr i) hR
    have hMass := hM.monotoneOn_normalizedBallMass p (mem_Ioi.mpr hiR)
      (mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)) (hJ i hi).le
    simp only [zpow_neg, zpow_natCast, one_pow, inv_one, one_mul] at hMass
    refine (ENNReal.toReal_le_toReal (hW_fin i) ENNReal.ofReal_ne_top).mp ?_
    have hC_nonneg : 0 ≤ R ^ N * (weight M).real (ball p 1) :=
      mul_nonneg (pow_nonneg hR.le N) ENNReal.toReal_nonneg
    rw [hW i, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (hr i).le, show C.toReal = _ from ENNReal.toReal_ofReal hC_nonneg]
    calc
      _ = R ^ N * ((r i * R) ^ N)⁻¹ * (weight M).real (ball p (r i * R)) := by
        rw [mul_pow, mul_inv]
        field_simp [hR.ne', (hr i).ne']
        rfl
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hMass (pow_nonneg hR.le N)
  refine ⟨C + S, ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.2 fun i _ => hW_fin i⟩, ?_⟩
  intro i
  have hpre : closedBall (0 : Vec D × PlaneMatrix D) ((n : ℝ) + 1) ⊆ Prod.fst ⁻¹' ball 0 R := by
    intro q hq
    have hnorm : ‖q‖ ≤ (n : ℝ) + 1 := by simpa only [mem_closedBall, dist_zero_right] using hq
    change q.1 ∈ ball 0 R
    rw [mem_ball, dist_zero_right]
    exact (norm_fst_le q).trans_lt (hnorm.trans_lt (by dsimp only [R]; linarith))
  have hLift : blowup N M p (r i) (closedBall 0 ((n : ℝ) + 1)) ≤ W i := by
    change _ ≤ weight (blowup N M p (r i)) (ball 0 R)
    rw [weight, Measure.map_apply measurable_fst measurableSet_ball]
    exact measure_mono hpre
  refine hLift.trans ?_
  by_cases hi : J ≤ i
  · exact (hTail i hi).trans le_self_add
  · exact (Finset.single_le_sum (f := W) (fun _ _ => zero_le) (Finset.mem_range.mpr (lt_of_not_ge hi))).trans
      le_add_self

end Schauder.Analyticity
