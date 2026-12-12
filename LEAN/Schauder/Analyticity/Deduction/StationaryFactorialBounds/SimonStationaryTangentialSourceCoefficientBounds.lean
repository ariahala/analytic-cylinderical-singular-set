import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceChain
import Schauder.Analyticity.Deduction.CauchyMajorization.OrderedPartitionCompositionWeights
import Schauder.Analyticity.Deduction.CauchyMajorization.OrderedCompositionSumEquivalence

/-! # Factorial counting for the evaluated spatial chain rule -/

namespace Schauder.Analyticity
open scoped BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

/-- Summing the proper-block terms of an evaluated jet gives the ordinary
ordered-composition coefficients with the total factorial extracted. -/
theorem norm_stationarySourceChainJet_le_orderedCompositionSum
    {Q : E → F} {w x : E} (z : (c : OrderedFinpartition m) → Fin c.length → E)
    (a : ℕ → ℝ) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hQ : ∀ o, ‖iteratedFDeriv ℝ o Q w‖ ≤ (o.factorial:ℝ)*(C*L^o))
    (hZ : ∀ c : OrderedFinpartition m, 2 ≤ c.length → ∀ i,
      ‖z c i‖ ≤ 2*((c.partSize i).factorial:ℝ)*a (c.partSize i)) :
    ‖stationarySourceChainJet Q w x z‖ ≤ ‖fderiv ℝ Q w‖*‖x‖ +
      (m.factorial:ℝ)*∑ ν ∈ Finset.range (m-1), (C*(2*L)^(ν+2))*orderedCompositionSum a (ν+2) m := by
  rw [← sum_composition_two_le_eq_orderedCompositionSum a (fun o => C*(2*L)^o) m,
    ← sum_orderedFinpartition_factorial_two_le_eq_sum_composition a (fun o => C*(2*L)^o) m]
  unfold stationarySourceChainJet
  apply (norm_add_le _ _).trans
  refine add_le_add ((fderiv ℝ Q w).le_opNorm x) ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
  intro c hc
  have h := (iteratedFDeriv ℝ c.length Q w).le_opNorm (z c)
  refine h.trans ((mul_le_mul (hQ _) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => hZ c (Finset.mem_filter.mp hc).2 i)) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (by positivity)).trans_eq ?_)
  simp_rw [mul_assoc (2:ℝ) _ _]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
  ring

end Schauder.Analyticity
