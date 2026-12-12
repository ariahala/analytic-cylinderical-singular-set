import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Data.Finset.Powerset

/-! # Uniform factorial derivative bounds on a smaller power-series ball -/

namespace Schauder.Analyticity

open scoped BigOperators ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The iterated derivative of a power-series sum has norm at most the
norm of its coefficient times the number of permutations of the slots. -/
theorem norm_iteratedFDeriv_le_factorial_mul_powerSeriesCoeff
    {f : E → F} {p : FormalMultilinearSeries ℝ E F} {x : E} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f p x r) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (n.factorial : ℝ) * ‖p n‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  intro w
  rw [h.iteratedFDeriv_eq_sum_of_completeSpace]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n (w ∘ σ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖w i‖ := by
      apply Finset.sum_le_sum
      intro σ _
      have hprod : ∏ i, ‖(w ∘ σ) i‖ = ∏ i, ‖w i‖ := Equiv.prod_comp σ (fun i => ‖w i‖)
      simpa only [hprod] using (p n).le_opNorm (w ∘ σ)
    _ = _ := by simp [Fintype.card_perm, mul_assoc]

omit [CompleteSpace F] in
/-- Geometric coefficient bounds remain geometric uniformly when the
series is centered at a nearby point. The factor `2` permits a simple
bound by the number of all subsets of the derivative slots. -/
theorem norm_changeOrigin_le_of_geometric_coefficients (p : FormalMultilinearSeries ℝ E F)
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 < L) (hp : ∀ n, ‖p n‖ ≤ C * L ^ n)
    {z : E} (hz : L * ‖z‖ ≤ 1/4) (n : ℕ) :
    ‖p.changeOrigin z n‖ ≤ 2 * C * (2 * L) ^ n := by
  let A := C * (2 * L) ^ n
  have hA : 0 ≤ A := mul_nonneg hC (pow_nonneg (mul_nonneg zero_le_two hL.le) _)
  have hGeom : Summable (fun m : ℕ => A * (1/2 : ℝ) ^ m) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)).mul_left A
  have hBound (m : ℕ) : ‖p.changeOriginSeries n m (fun _ => z)‖ ≤ A * (1/2 : ℝ) ^ m := by
    let S := {t : Finset (Fin (n + m)) // t.card = m}
    have hcard : Fintype.card S ≤ 2 ^ (n+m) := by
      calc
        _ ≤ Fintype.card (Finset (Fin (n + m))) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        _ = _ := by simp
    have h₀ : ‖p.changeOriginSeries n m (fun _ => z)‖ ≤ (Fintype.card S : ℝ) * ‖p (n+m)‖ * ‖z‖ ^ m := by
      have h := p.nnNorm_changeOriginSeries_apply_le_tsum n m z
      have h' := (NNReal.coe_le_coe.mpr h : (‖p.changeOriginSeries n m (fun _ => z)‖₊ : ℝ) ≤ _)
      simpa [S, tsum_fintype, nsmul_eq_mul, mul_assoc] using h'
    calc
      _ ≤ (Fintype.card S : ℝ) * ‖p (n+m)‖ * ‖z‖ ^ m := h₀
      _ ≤ (2 : ℝ) ^ (n+m) * (C * L ^ (n+m)) * ‖z‖ ^ m := by
        gcongr
        · exact_mod_cast hcard
        · exact hp (n+m)
      _ = A * (2 * L * ‖z‖) ^ m := by
        dsimp only [A]
        rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hz]) _) hA
  change ‖∑' m, p.changeOriginSeries n m (fun _ => z)‖ ≤ _
  calc
    _ ≤ ∑' m : ℕ, A * (1/2 : ℝ) ^ m := tsum_of_norm_bounded hGeom.hasSum hBound
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; dsimp [A]; ring

/-- Analytic expansions with a common geometric coefficient bound supply
one factorial derivative bound over the smaller chart neighborhood. -/
theorem norm_iteratedFDeriv_le_on_smaller_powerSeries_ball
    {f : E → F} {p : FormalMultilinearSeries ℝ E F} {x z : E} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f p x r) (hzr : (‖z‖₊ : ℝ≥0∞) < r)
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 < L) (hp : ∀ n, ‖p n‖ ≤ C * L ^ n)
    (hz : L * ‖z‖ ≤ 1/4) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f (x + z)‖ ≤ (n.factorial : ℝ) * (2 * C * (2 * L) ^ n) :=
  (norm_iteratedFDeriv_le_factorial_mul_powerSeriesCoeff (h.changeOrigin hzr) n).trans
    (mul_le_mul_of_nonneg_left (norm_changeOrigin_le_of_geometric_coefficients p hC hL hp hz n)
      (Nat.cast_nonneg _))

end Schauder.Analyticity
