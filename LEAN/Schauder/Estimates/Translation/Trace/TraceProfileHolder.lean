import Schauder.Estimates.Translation.Trace.TraceMollifierDerivativeBounds

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open MeasureTheory
open scoped NNReal Convolution

/-- A signed compact profile acting by translation at scale (r). -/
noncomputable def traceProfileIntegral {n : ℕ} (ψ : Vec n → ℝ)
    (F : Vec n → E) (p : Point n) : E :=
  ∫ z, ψ z • F (p.2 - p.1 • z)

/-- At positive scale the weighted profile convolution equals the undilated
profile integral. -/
theorem scale_pow_smul_traceProfile_convolution_eq {n : ℕ}
    (j : ℕ) (ψ : Vec n → ℝ) (F : Vec n → E) {r : ℝ} (hr : 0 < r) (y : Vec n) :
    r ^ j • (scaledTraceProfile j ψ r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) y =
      traceProfileIntegral ψ F (r, y) := by
  rw [scaledTraceProfile_convolution_eq j ψ F hr y, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
  rfl

private theorem norm_traceProfile_shift_sub_le {n : ℕ} (p q : Point n)
    {z : Vec n} (hz : ‖z‖ ≤ 1) :
    ‖(p.2 - p.1 • z) - (q.2 - q.1 • z)‖ ≤ jointDist p q := by
  have heq : (p.2 - p.1 • z) - (q.2 - q.1 • z) =
      (p.2 - q.2) - (p.1 - q.1) • z := by
    rw [sub_smul]
    abel
  calc
    ‖(p.2 - p.1 • z) - (q.2 - q.1 • z)‖ =
        ‖(p.2 - q.2) - (p.1 - q.1) • z‖ := congrArg norm heq
    _ ≤ ‖p.2 - q.2‖ + ‖(p.1 - q.1) • z‖ := norm_sub_le _ _
    _ = ‖p.2 - q.2‖ + |p.1 - q.1| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖p.2 - q.2‖ + |p.1 - q.1| * 1 :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hz (abs_nonneg _))
    _ = jointDist p q := by simp only [jointDist, mul_one, add_comm]

/-- The signed-profile integral has joint Hölder control, with the absolute
mass of a unit-ball profile as the multiplier. -/
theorem norm_sub_traceProfileIntegral_le_holder {n : ℕ}
    {ψ : Vec n → ℝ} (hψ : Continuous ψ)
    (hK : tsupport ψ ⊆ Metric.closedBall (0 : Vec n) 1)
    {A α : ℝ≥0} (hα : 0 < α) {F : Vec n → E} (hF : HolderWith A α F)
    (p q : Point n) :
    ‖traceProfileIntegral ψ F p - traceProfileIntegral ψ F q‖ ≤
      (∫ z, ‖ψ z‖) * ((A : ℝ) * jointDist p q ^ (α : ℝ)) := by
  have hc : HasCompactSupport ψ :=
    (isCompact_closedBall (0 : Vec n) 1).of_isClosed_subset isClosed_closure hK
  have hi (s : Point n) : Integrable (fun z : Vec n => ψ z • F (s.2 - s.1 • z)) := by
    have hshift : Continuous (fun z : Vec n => s.2 - s.1 • z) :=
      continuous_const.sub (continuous_id.const_smul s.1)
    exact (hψ.smul ((hF.continuous hα).comp hshift)).integrable_of_hasCompactSupport hc.smul_right
  have hnorm : Integrable (fun z => ‖ψ z‖) := (hψ.integrable_of_hasCompactSupport hc).norm
  let M := (A : ℝ) * jointDist p q ^ (α : ℝ)
  unfold traceProfileIntegral
  rw [← integral_sub (hi p) (hi q)]
  calc
    _ ≤ ∫ z : Vec n, ‖ψ z‖ * M := by
      refine norm_integral_le_of_norm_le (hnorm.mul_const M)
        (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ tsupport ψ
      · have hz₁ : ‖z‖ ≤ 1 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hK hz
        have hshift := norm_traceProfile_shift_sub_le p q hz₁
        have hf : ‖F (p.2 - p.1 • z) - F (q.2 - q.1 • z)‖ ≤ M := by
          have hd := hF.dist_le (p.2 - p.1 • z) (q.2 - q.1 • z)
          rw [dist_eq_norm, dist_eq_norm] at hd
          exact hd.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hshift α.coe_nonneg) A.coe_nonneg)
        rw [← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_left hf (norm_nonneg _)
      · have hzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp only [hzero, zero_smul, sub_self, norm_zero, zero_mul, le_refl]
    _ = _ := by rw [integral_mul_const]

/-- A zero-mass profile gives zero weighted trace at scale zero. -/
theorem traceProfileIntegral_zero_of_integral_eq_zero {n : ℕ}
    {ψ : Vec n → ℝ} (hψ : (∫ z, ψ z) = 0) (F : Vec n → E) (y : Vec n) :
    traceProfileIntegral ψ F (0, y) = 0 := by
  simp only [traceProfileIntegral, zero_smul, sub_zero]
  rw [integral_smul_const, hψ, zero_smul]

end Schauder
