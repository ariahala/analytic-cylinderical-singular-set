import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonNearbyModelPatchMass

/-! # Returning rescaled ball masses to the original coordinates -/

namespace Schauder.Analyticity

open MeasureTheory Metric
open scoped ENNReal

variable {D : ℕ}

/-- Positive dilations transport the rescaled ball mass to the physical ball
with the expected dimensional factor. -/
theorem weight_real_blowup_ball_mul_pow (N : ℕ) (M : VarifoldMeasure D) (p x : Vec D)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (weight (blowup N M p r)).real (ball (r⁻¹ • (x-p)) t) * r ^ N =
      (weight M).real (ball x (r*t)) := by
  have hCenter : p + r • (r⁻¹ • (x-p)) = x := by
    rw [smul_inv_smul₀ hr.ne']
    abel
  simp only [Measure.real,weight_blowup_ball N M p _ t hr,hCenter,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le]
  have hPow : r^N ≠ 0 := (pow_pos hr N).ne'
  field_simp

/-- A normalized upper mass bound has the same constant in the corresponding
physical ball. -/
theorem weight_real_ball_lt_of_blowup_ball_lt (N : ℕ) (M : VarifoldMeasure D) (p x : Vec D)
    {r : ℝ} (hr : 0 < r) {t A : ℝ}
    (hMass : (weight (blowup N M p r)).real (ball (r⁻¹ • (x-p)) t) < A * t^N) :
    (weight M).real (ball x (r*t)) < A * (r*t)^N := by
  rw [← weight_real_blowup_ball_mul_pow N M p x hr t]
  calc
    _ < (A*t^N) * r^N := mul_lt_mul_of_pos_right hMass (pow_pos hr N)
    _ = _ := by rw [mul_pow]; ring

/-- In the blow-up at scale `8ρ`, the normalized ball of radius `t/8`
corresponds to the physical comparison ball of radius `ρt`. -/
theorem weight_real_ball_lt_of_blowup_eight_ball_lt (N : ℕ) (M : VarifoldMeasure D)
    (p x : Vec D) {ρ : ℝ} (hρ : 0 < ρ) {t A : ℝ}
    (hMass : (weight (blowup N M p (8*ρ))).real
      (ball ((8*ρ)⁻¹ • (x-p)) (t/8)) < A * (t/8)^N) :
    (weight M).real (ball x (ρ*t)) < A * (ρ*t)^N := by
  have hRadius : (8*ρ)*(t/8) = ρ*t := by ring
  simpa only [hRadius] using weight_real_ball_lt_of_blowup_ball_lt N M p x
    (show 0 < 8*ρ by positivity) hMass

end Schauder.Analyticity
