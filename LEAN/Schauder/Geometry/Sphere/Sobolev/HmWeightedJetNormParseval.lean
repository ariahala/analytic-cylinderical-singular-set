import Schauder.HarmonicMapFixedEstimate
import Schauder.Geometry.Link.Jets.LinkJetNormIdentity

namespace Schauder

open scoped BigOperators InnerProductSpace

/-- The projected ambient frame computes the covariant tensor contraction
of a harmonic-map jet, with the chart volume density as its weight. -/
theorem LinkAtlas.sum_norm_sq_hmWeightedJet
    (P : LinkAtlas 2 hmSphere) {s : ℕ} (u : hmSphere → Vec 3)
    (j : Fin (s + 1)) (i : Fin P.count) (p : Vec 2)
    (hp : p ∈ P.integrationCell i) :
    let x : Vec 2 → hmSphere := P.param i
    ∑ a : (Fin j.val → Fin 3), ‖hmWeightedJet P u ⟨j, (i, a)⟩ p‖ ^ 2 =
      Real.sqrt (linkChartMetric x p).det *
        (∑ I : (Fin j.val → Fin 2), ∑ J : (Fin j.val → Fin 2),
          (∏ b : Fin j.val, (linkChartMetric x p)⁻¹ (I b) (J b)) *
            ⟪hmChartJet x u j.val p I, hmChartJet x u j.val p J⟫_ℝ) := by
  let x : Vec 2 → hmSphere := P.param i
  let η := Real.sqrt (Real.sqrt (linkChartMetric x p).det)
  let v (I : Fin j.val → Fin 2) := hmChartJet x u j.val p I
  let C (I : Fin j.val → Fin 2) (a : Fin j.val → Fin 3) :=
    ∏ b : Fin j.val, projectedChartCoeff x p (I b) (a b)
  let w (a : Fin j.val → Fin 3) : Vec 3 := ∑ I, C I a • v I
  have hweight (a : Fin j.val → Fin 3) :
      hmWeightedJet P u ⟨j, (i, a)⟩ p = η • w a := by
    unfold hmWeightedJet
    rw [Set.indicator_of_mem hp]
  have hframe (a : Fin j.val → Fin 3) :
      ‖w a‖ ^ 2 = ∑ I : Fin j.val → Fin 2, ∑ J : Fin j.val → Fin 2,
        (C I a * C J a) * ⟪v I, v J⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ I, C I a • v I, ∑ J, C J a • v J⟫_ℝ = _
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hslot (I J : Fin j.val → Fin 2) :
      ∑ a : Fin j.val → Fin 3, C I a * C J a =
        ∏ b : Fin j.val, (linkChartMetric x p)⁻¹ (I b) (J b) := by
    have hprod := Fintype.prod_sum fun (b : Fin j.val) (a : Fin 3) =>
      projectedChartCoeff x p (I b) a * projectedChartCoeff x p (J b) a
    simp_rw [C, ← Finset.prod_mul_distrib]
    rw [← hprod]
    exact Finset.prod_congr rfl fun b _ =>
      P.sum_projectedChartCoeff_mul hp.1 (I b) (J b)
  have hcontract :
      ∑ a : Fin j.val → Fin 3, ‖w a‖ ^ 2 =
        ∑ I : Fin j.val → Fin 2, ∑ J : Fin j.val → Fin 2,
          (∏ b : Fin j.val, (linkChartMetric x p)⁻¹ (I b) (J b)) *
            ⟪v I, v J⟫_ℝ := by
    simp_rw [hframe]
    calc
      _ = ∑ I : Fin j.val → Fin 2, ∑ J : Fin j.val → Fin 2,
          ∑ a : Fin j.val → Fin 3, (C I a * C J a) * ⟪v I, v J⟫_ℝ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        simp_rw [← Finset.sum_mul, hslot]
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hηsq : η ^ 2 = Real.sqrt (linkChartMetric x p).det :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  change (∑ a : Fin j.val → Fin 3, ‖hmWeightedJet P u ⟨j, (i, a)⟩ p‖ ^ 2) =
    Real.sqrt (linkChartMetric x p).det *
      (∑ I : Fin j.val → Fin 2, ∑ J : Fin j.val → Fin 2,
        (∏ b : Fin j.val, (linkChartMetric x p)⁻¹ (I b) (J b)) *
          ⟪v I, v J⟫_ℝ)
  calc
    _ = η ^ 2 * ∑ a : Fin j.val → Fin 3, ‖w a‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [hweight, norm_smul, Real.norm_of_nonneg hη, mul_pow]
    _ = _ := by rw [hηsq, hcontract]

end Schauder
