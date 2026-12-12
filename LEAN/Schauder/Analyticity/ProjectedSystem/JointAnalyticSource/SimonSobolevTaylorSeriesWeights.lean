import Schauder.Analyticity.Foundations.SharedAnalysis.BilinearPowerSeries
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Taylor series with Sobolev coefficients and angular inputs -/

namespace Schauder.Analyticity

open scoped BigOperators ENNReal NNReal

variable {𝕜 H I : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H]
  [NormedSpace 𝕜 H] [Fintype I]

/-- Replace the scalar coordinates in a finite basis expansion by elements
of a space with a bounded bilinear product. Each word multiplies its jet
coordinates into the corresponding coefficient. The degree-zero term uses
the coefficient itself and requires no multiplicative identity on H. -/
noncomputable def basisProductPowerSeries (B : H →L[𝕜] H →L[𝕜] H)
    (c : (n : ℕ) → (Fin n → I) → H) : FormalMultilinearSeries 𝕜 (I → H) H := by
  classical
  exact fun n => ∑ w : Fin n → I,
    ((ContinuousLinearMap.apply 𝕜 H (c n w)).compContinuousMultilinearMap
      (bilinearPowerCoeff B (n + 1)).curryRight).compContinuousLinearMap
        (fun j => ContinuousLinearMap.proj (w j))

/-- The word expansion evaluated on a tuple of coordinate arrays. -/
theorem basisProductPowerSeries_apply (B : H →L[𝕜] H →L[𝕜] H)
    (c : (n : ℕ) → (Fin n → I) → H) (n : ℕ) (u : Fin n → I → H) :
    basisProductPowerSeries B c n u = ∑ w : Fin n → I,
      bilinearPowerCoeff B (n + 1) (Fin.snoc (fun j => u j (w j)) (c n w)) := by
  classical
  simp [basisProductPowerSeries, ContinuousMultilinearMap.curryRight_apply]

/-- A degree with zero angular coefficient has zero lifted coefficient. -/
theorem basisProductPowerSeries_eq_zero_of_coefficients (B : H →L[𝕜] H →L[𝕜] H)
    (c : (n : ℕ) → (Fin n → I) → H) (n : ℕ) (hc : ∀ w, c n w = 0) :
    basisProductPowerSeries B c n = 0 := by
  classical
  ext u
  rw [basisProductPowerSeries_apply, zero_apply]
  apply Finset.sum_eq_zero
  intro w _
  exact (bilinearPowerCoeff B (n + 1)).map_coord_zero (Fin.last n) (by simp [hc])

/-- Operator-norm control accounts for one multiplication per coordinate and
the number of words at a given degree. -/
theorem norm_basisProductPowerSeries_le (B : H →L[𝕜] H →L[𝕜] H)
    (c : (n : ℕ) → (Fin n → I) → H) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hc : ∀ n w, ‖c n w‖ ≤ C * L ^ n) (n : ℕ) :
    ‖basisProductPowerSeries B c n‖ ≤ C * ((Fintype.card I : ℝ) * ‖B‖ * L) ^ n := by
  classical
  refine (basisProductPowerSeries B c n).opNorm_le_bound (by positivity) fun u => ?_
  rw [basisProductPowerSeries_apply]
  calc
    _ ≤ ∑ w : Fin n → I,
        ‖bilinearPowerCoeff B (n + 1) (Fin.snoc (fun j => u j (w j)) (c n w))‖ := norm_sum_le _ _
    _ ≤ ∑ _w : Fin n → I, (‖B‖ ^ n * ∏ j, ‖u j‖) * (C * L ^ n) := by
      apply Finset.sum_le_sum
      intro w _
      exact ((bilinearPowerCoeff B (n + 1)).norm_map_snoc_le (fun j => u j (w j)) (c n w)).trans
        (mul_le_mul
          (mul_le_mul (norm_bilinearPowerCoeff_succ_le B n)
            (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => norm_le_pi_norm (u j) (w j))
            (by positivity) (by positivity))
          (hc n w) (norm_nonneg _) (by positivity))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, mul_pow]
      ring

/-- The geometric coefficient bound gives a common convergence radius for
the angular Taylor lift. -/
theorem le_radius_basisProductPowerSeries (B : H →L[𝕜] H →L[𝕜] H)
    (c : (n : ℕ) → (Fin n → I) → H) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hc : ∀ n w, ‖c n w‖ ≤ C * L ^ n) {r : ℝ≥0}
    (hr : ((Fintype.card I : ℝ) * ‖B‖ * L) * (r : ℝ) < 1) :
    (r : ℝ≥0∞) ≤ (basisProductPowerSeries B c).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable
  refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left C).of_nonneg_of_le
    (fun n => by positivity) fun n => ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_basisProductPowerSeries_le B c hC hL hc n) (by positivity)

/-- The lifted series defines an analytic map of the angular coordinates
throughout any positive ball on which the common geometric majorant converges. -/
theorem hasFPowerSeriesOnBall_basisProductPowerSeries [CompleteSpace H]
    (B : H →L[𝕜] H →L[𝕜] H) (c : (n : ℕ) → (Fin n → I) → H)
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hc : ∀ n w, ‖c n w‖ ≤ C * L ^ n)
    {r : ℝ≥0} (hr : 0 < r) (hgeom : ((Fintype.card I : ℝ) * ‖B‖ * L) * (r : ℝ) < 1) :
    HasFPowerSeriesOnBall (basisProductPowerSeries B c).sum (basisProductPowerSeries B c)
      0 (r : ℝ≥0∞) := by
  have hr' : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr hr
  have hrad := le_radius_basisProductPowerSeries B c hC hL hc hgeom
  exact ((basisProductPowerSeries B c).hasFPowerSeriesOnBall (hr'.trans_le hrad)).mono hr' hrad

/-- Subtracting the constant and linear coefficients before lifting
preserves their vanishing in the Sobolev-coordinate norm. -/
theorem basisProductPowerSeries_sum_zero_and_fderiv_zero [CompleteSpace H]
    (B : H →L[𝕜] H →L[𝕜] H) (c : (n : ℕ) → (Fin n → I) → H)
    {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall (basisProductPowerSeries B c).sum (basisProductPowerSeries B c) 0 r)
    (hc₀ : ∀ w, c 0 w = 0) (hc₁ : ∀ w, c 1 w = 0) :
    (basisProductPowerSeries B c).sum 0 = 0 ∧ fderiv 𝕜 (basisProductPowerSeries B c).sum 0 = 0 := by
  constructor
  · rw [← h.coeff_zero (fun _ => 0), basisProductPowerSeries_eq_zero_of_coefficients B c 0 hc₀]
    rfl
  · rw [h.hasFPowerSeriesAt.hasFDerivAt.fderiv, basisProductPowerSeries_eq_zero_of_coefficients B c 1 hc₁,
      map_zero]

variable {F : Type*} [NormedCommRing F] [NormedSpace 𝕜 F]

private theorem eval_bilinearPowerCoeff (B : H →L[𝕜] H →L[𝕜] H)
    (ev : H →L[𝕜] F) (hev : ∀ a b, ev (B a b) = ev a * ev b) (n : ℕ)
    (u : Fin (n + 1) → H) :
    ev (bilinearPowerCoeff B (n + 1) u) = ∏ j, ev (u j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [bilinearPowerCoeff_succ_succ_apply, hev, ih]
    exact (Fin.prod_univ_succ fun j => ev (u j)).symm

/-- Continuous point evaluation compatible with multiplication gives the
ordinary scalar word expansion of each lifted coefficient. -/
theorem eval_basisProductPowerSeries (B : H →L[𝕜] H →L[𝕜] H)
    (c : (n : ℕ) → (Fin n → I) → H) (ev : H →L[𝕜] F)
    (hev : ∀ a b, ev (B a b) = ev a * ev b) (n : ℕ) (u : Fin n → I → H) :
    ev (basisProductPowerSeries B c n u) = ∑ w : Fin n → I,
      (∏ j, ev (u j (w j))) * ev (c n w) := by
  classical
  rw [basisProductPowerSeries_apply, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [eval_bilinearPowerCoeff B ev hev, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

end Schauder.Analyticity
