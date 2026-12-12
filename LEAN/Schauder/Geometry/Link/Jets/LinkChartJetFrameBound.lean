import Schauder.Geometry.Link.Jets.LinkFrameJetReconstruction

namespace Schauder

open scoped BigOperators InnerProductSpace

noncomputable section

/-- The projected ambient-frame jet controls each chart component, with one
factor of the chart-vector norm for each covariant slot. -/
theorem LinkAtlas.norm_linkChartJet_le_frameNorm
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) (j : ℕ) (I : Fin j → Fin l) :
    ‖linkChartJet (A.param i) u.val j p.val I‖ ≤
      (∏ b : Fin j, ‖linkChartVector (A.param i) (I b) p.val‖) *
        Real.sqrt (∑ a : Fin j → Fin d, ‖linkFrameJet (A.param i) u.val j a p.val‖ ^ 2) := by
  classical
  let X (b : Fin j) := linkChartVector (A.param i) (I b) p.val
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let C (b : Fin j) (a : Fin d) :=
    ⟪X b, (EuclideanSpace.single a 1 : Vec d)⟫_ℝ
  let Q (a : Fin j → Fin d) := ∏ b : Fin j, C b (a b)
  let V (a : Fin j → Fin d) := linkFrameJet (A.param i) u.val j a p.val
  have hslot (b : Fin j) : (∑ a : Fin d, (C b a) ^ 2) = ‖X b‖ ^ 2 := by
    calc
      _ = ∑ a : Fin d, ⟪X b, e a⟫_ℝ * ⟪e a, X b⟫_ℝ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [C, e, EuclideanSpace.basisFun_apply, pow_two]
        rw [real_inner_comm (EuclideanSpace.single a 1 : Vec d) (X b)]
      _ = ⟪X b, X b⟫_ℝ := e.sum_inner_mul_inner (X b) (X b)
      _ = _ := real_inner_self_eq_norm_sq _
  have hcoeff : (∑ a : Fin j → Fin d, |Q a| ^ 2) =
      (∏ b : Fin j, ‖X b‖) ^ 2 := by
    calc
      _ = ∑ a : Fin j → Fin d, ∏ b : Fin j, (C b (a b)) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sq_abs]
        simp only [Q, pow_two, ← Finset.prod_mul_distrib]
      _ = ∏ b : Fin j, ∑ a : Fin d, (C b a) ^ 2 :=
        (Fintype.prod_sum fun (b : Fin j) (a : Fin d) => (C b a) ^ 2).symm
      _ = _ := by
        simp only [hslot]
        simp only [pow_two, ← Finset.prod_mul_distrib]
  have hprod : 0 ≤ ∏ b : Fin j, ‖X b‖ :=
    Finset.prod_nonneg fun b _ => norm_nonneg (X b)
  have hsum : 0 ≤ ∑ a : Fin j → Fin d, |Q a| * ‖V a‖ :=
    Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg (Q a)) (norm_nonneg (V a))
  rw [A.linkChartJet_eq_sum_linkFrameJet i p.val p.property u.val j I]
  change ‖∑ a : Fin j → Fin d, Q a • V a‖ ≤
    (∏ b : Fin j, ‖X b‖) * Real.sqrt (∑ a : Fin j → Fin d, ‖V a‖ ^ 2)
  calc
    _ ≤ ∑ a : Fin j → Fin d, ‖Q a • V a‖ := norm_sum_le _ _
    _ = ∑ a : Fin j → Fin d, |Q a| * ‖V a‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ = Real.sqrt ((∑ a : Fin j → Fin d, |Q a| * ‖V a‖) ^ 2) :=
      (Real.sqrt_sq hsum).symm
    _ ≤ Real.sqrt ((∑ a : Fin j → Fin d, |Q a| ^ 2) *
        (∑ a : Fin j → Fin d, ‖V a‖ ^ 2)) :=
      Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    _ = _ := by rw [hcoeff, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hprod]

end

end Schauder
