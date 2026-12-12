import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceChain

/-! # A bound uniform in the signed step for every proper chain-rule term -/

namespace Schauder.Analyticity
open Metric Set
open scoped BigOperators

/-- Bound for the lower-order remainder when all old jets and the signed
differences of their proper subjets are bounded by a common constant. -/
noncomputable def stationarySourceJetRemainder (m : ℕ) (B : ℕ → ℝ) (M : ℝ) : ℝ :=
  B 2*M*M + ∑ c : OrderedFinpartition m with 2 ≤ c.length,
    (B (c.length+1)*M*M^c.length + B c.length*(c.length:ℝ)*M^(c.length-1)*M)

theorem norm_smul_sub_stationarySourceChainJet_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {Q : E → F} {r : ℝ} (ha : AnalyticOnNhd ℝ Q (ball 0 r))
    {u v : E} (hu : u ∈ ball 0 r) (hv : v ∈ ball 0 r)
    (B : ℕ → ℝ) (hB : ∀ w ∈ ball 0 r, ∀ i, ‖iteratedFDeriv ℝ i Q w‖ ≤ B i)
    (x y : E) (z z' : (c : OrderedFinpartition m) → Fin c.length → E)
    (a M : ℝ) (hbase : ‖a • (u-v)‖ ≤ M) (htop : ‖y‖ ≤ M)
    (hz : ∀ c : OrderedFinpartition m, 2 ≤ c.length →
      ‖z c‖ ≤ M ∧ ‖z' c‖ ≤ M ∧ ‖a • (z c-z' c)‖ ≤ M) :
    ‖a • (stationarySourceChainJet Q u x z - stationarySourceChainJet Q v y z')‖ ≤
      ‖fderiv ℝ Q u‖ * ‖a • (x-y)‖ + stationarySourceJetRemainder m B M := by
  have h := norm_smul_sub_stationarySourceChainJet_sub_linear_le ha hu hv B hB x y z z' a
  have hB₀ (j : ℕ) : 0 ≤ B j := (norm_nonneg _).trans (hB u hu j)
  have hM : 0 ≤ M := (norm_nonneg y).trans htop
  refine (norm_le_norm_add_norm_sub' _ (fderiv ℝ Q u (a • (x-y)))).trans ?_
  apply add_le_add ((fderiv ℝ Q u).le_opNorm _)
  apply h.trans
  apply add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hbase (hB₀ _)) htop
    (norm_nonneg _) (mul_nonneg (hB₀ _) hM))
  apply Finset.sum_le_sum
  intro c hc
  obtain ⟨hz₁,hz₂,hzd⟩ := hz c (Finset.mem_filter.mp hc).2
  have hp : (∏ i, ‖z' c i‖) ≤ M^c.length := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (Finset.prod_le_prod₀ (fun i (_ : i ∈ Finset.univ) => norm_nonneg (z' c i))
        (fun i _ => (norm_le_pi_norm (z' c) i).trans hz₂))
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hbase (hB₀ _)) hp
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (mul_nonneg (hB₀ _) hM))
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      ((norm_nonneg _).trans (le_max_left _ _)) (max_le hz₁ hz₂) _) (mul_nonneg (hB₀ _) (Nat.cast_nonneg _)))
      hzd (norm_nonneg _) (mul_nonneg (mul_nonneg (hB₀ _) (Nat.cast_nonneg _)) (pow_nonneg hM _)))

end Schauder.Analyticity
