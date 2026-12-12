import Schauder.Geometry.Link.Jacobi.LinkJacobiChartTrace

namespace Schauder

open scoped BigOperators

/-- The order-two sphere jet in the projected ambient frame has the same trace
as the inverse-metric contraction in chart coordinates, with the chart weight. -/
theorem LinkAtlas.sum_hmWeightedJet_two {s : ℕ} (P : LinkAtlas 2 hmSphere)
    (hs : 2 ≤ s) (u : hmSphere → Vec 3) {i : Fin P.count} {p : Vec 2}
    (hp : p ∈ P.integrationCell i) :
    (∑ a : Fin 3, hmWeightedJet P (s := s) u
      ⟨⟨2, Nat.lt_succ_of_le hs⟩, i, fun _ => a⟩ p) =
      Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) •
        (∑ I : Fin 2 → Fin 2, (linkChartMetric (P.param i) p)⁻¹ (I 0) (I 1) •
          hmChartJet (P.param i) u 2 p I) := by
  dsimp only [hmWeightedJet]
  simp only [Set.indicator_of_mem hp]
  rw [← Finset.smul_sum]
  apply congrArg (fun v : Vec 3 =>
    Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) • v)
  simp only [Fin.prod_univ_two]
  calc
    _ = ∑ I : Fin 2 → Fin 2, ∑ a : Fin 3,
          (projectedChartCoeff (P.param i) p (I 0) a *
            projectedChartCoeff (P.param i) p (I 1) a) •
              hmChartJet (P.param i) u 2 p I := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← Finset.sum_smul, P.sum_projectedChartCoeff_mul hp.1 (I 0) (I 1)]

end Schauder
