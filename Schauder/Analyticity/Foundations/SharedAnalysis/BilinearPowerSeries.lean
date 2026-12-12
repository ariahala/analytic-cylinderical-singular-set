import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! # Power series in a space with a continuous bilinear product -/

namespace Schauder.Analyticity

open scoped ENNReal NNReal

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Positive-degree multilinear products are nested to the right. The
coefficient of degree zero vanishes, so no multiplicative identity is needed. -/
noncomputable def bilinearPowerCoeff (B : E →L[𝕜] E →L[𝕜] E) :
    (n : ℕ) → E [×n]→L[𝕜] E
  | 0 => 0
  | 1 => (continuousMultilinearCurryFin1 𝕜 E E).symm (ContinuousLinearMap.id 𝕜 E)
  | n + 2 =>
    (((ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin (n + 1) => E) E E).flip
        (bilinearPowerCoeff B (n + 1))).comp B).uncurryLeft

@[simp] theorem bilinearPowerCoeff_one_apply (B : E →L[𝕜] E →L[𝕜] E) (v : Fin 1 → E) :
    bilinearPowerCoeff B 1 v = v 0 := by
  simp [bilinearPowerCoeff]

@[simp] theorem bilinearPowerCoeff_succ_succ_apply (B : E →L[𝕜] E →L[𝕜] E) (n : ℕ)
    (v : Fin (n + 2) → E) :
    bilinearPowerCoeff B (n + 2) v = B (v 0) (bilinearPowerCoeff B (n + 1) (fun i => v i.succ)) :=
  rfl

/-- Each additional variable costs at most the bilinear operator norm. -/
theorem norm_bilinearPowerCoeff_succ_le (B : E →L[𝕜] E →L[𝕜] E) (n : ℕ) :
    ‖bilinearPowerCoeff B (n + 1)‖ ≤ ‖B‖ ^ n := by
  induction n with
  | zero =>
    change ‖(continuousMultilinearCurryFin1 𝕜 E E).symm (ContinuousLinearMap.id 𝕜 E)‖ ≤ ‖B‖ ^ 0
    rw [LinearIsometryEquiv.norm_map, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    change ‖bilinearPowerCoeff B (n + 2)‖ ≤ ‖B‖ ^ (n + 1)
    rw [bilinearPowerCoeff, ContinuousLinearMap.uncurryLeft_norm]
    apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (norm_nonneg B) _)
    intro x
    change ‖(B x).compContinuousMultilinearMap (bilinearPowerCoeff B (n + 1))‖ ≤ ‖B‖ ^ (n + 1) * ‖x‖
    calc
      _ ≤ ‖B x‖ * ‖bilinearPowerCoeff B (n + 1)‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ (‖B‖ * ‖x‖) * ‖B‖ ^ n := mul_le_mul (B.le_opNorm x) ih (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- Lift scalar coefficients indexed from degree one to the corresponding
multilinear power coefficients of a bilinear product. -/
noncomputable def bilinearPowerSeries (B : E →L[𝕜] E →L[𝕜] E) (a : ℕ → 𝕜) :
    FormalMultilinearSeries 𝕜 E E
  | 0 => 0
  | n + 1 => a n • bilinearPowerCoeff B (n + 1)

@[simp] theorem bilinearPowerSeries_zero (B : E →L[𝕜] E →L[𝕜] E) (a : ℕ → 𝕜) :
    bilinearPowerSeries B a 0 = 0 := rfl

@[simp] theorem bilinearPowerSeries_succ (B : E →L[𝕜] E →L[𝕜] E) (a : ℕ → 𝕜) (n : ℕ) :
    bilinearPowerSeries B a (n + 1) = a n • bilinearPowerCoeff B (n + 1) := rfl

/-- The scalar majorant bounds the convergence radius of the lifted series. -/
theorem le_radius_bilinearPowerSeries (B : E →L[𝕜] E →L[𝕜] E) (a : ℕ → 𝕜) {r : ℝ≥0}
    (ha : Summable (fun n => ‖a n‖ * (‖B‖ * (r : ℝ)) ^ n)) :
    (r : ℝ≥0∞) ≤ (bilinearPowerSeries B a).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable
  refine (summable_nat_add_iff 1).1 ((ha.mul_right (r : ℝ)).of_nonneg_of_le (fun n => by positivity) ?_)
  intro n
  rw [bilinearPowerSeries_succ]
  calc
    _ ≤ (‖a n‖ * ‖B‖ ^ n) * (r : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_right
      ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_bilinearPowerCoeff_succ_le B n)
        (norm_nonneg _))) (by positivity)
    _ = _ := by rw [pow_succ, mul_pow]; ring

/-- The lifted series is a power series of its sum on any positive ball on
which the scalar majorant converges. -/
theorem hasFPowerSeriesOnBall_bilinearPowerSeries [CompleteSpace E]
    (B : E →L[𝕜] E →L[𝕜] E) (a : ℕ → 𝕜) {r : ℝ≥0} (hr : 0 < r)
    (ha : Summable (fun n => ‖a n‖ * (‖B‖ * (r : ℝ)) ^ n)) :
    HasFPowerSeriesOnBall (bilinearPowerSeries B a).sum (bilinearPowerSeries B a) 0 (r : ℝ≥0∞) := by
  have hr' : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr hr
  have hrad := le_radius_bilinearPowerSeries B a ha
  exact ((bilinearPowerSeries B a).hasFPowerSeriesOnBall (hr'.trans_le hrad)).mono hr' hrad

end Schauder.Analyticity
