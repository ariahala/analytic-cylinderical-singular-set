import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Factorial weights for ordered partitions and compositions -/

namespace Schauder.Analyticity

open Filter
open scoped BigOperators ContDiff ENNReal

private theorem scalarSeries_hasFPowerSeriesOnBall (a : ℕ → ℝ) (m : ℕ)
    (ha : ∀ j, m < j → a j = 0) :
    HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (E := ℝ) a)
      (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  have hr : p.radius = ⊤ := p.radius_eq_top_of_eventually_eq_zero
    ((eventually_gt_atTop m).mono fun j hj =>
      FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero ℝ (ha j hj))
  change HasFPowerSeriesOnBall p.sum p 0 ⊤
  rw [← hr]
  exact p.hasFPowerSeriesOnBall (by simp [hr])

private theorem iteratedFDeriv_scalarSeries_apply {f : ℝ → ℝ} {a : ℕ → ℝ} {r : ℝ≥0∞}
    {x : ℝ} (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) x r)
    (j : ℕ) (v : Fin j → ℝ) :
    iteratedFDeriv ℝ j f x v = ((j.factorial : ℝ) * a j) * ∏ i, v i := by
  rw [hf.iteratedFDeriv_eq_sum_of_completeSpace]
  calc
    _ = ∑ _σ : Equiv.Perm (Fin j), a j * ∏ i, v i := by
      apply Finset.sum_congr rfl
      intro σ _
      simp only [FormalMultilinearSeries.ofScalars, smul_apply,
        smul_eq_mul, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
      exact congrArg (a j * ·) (Equiv.prod_comp σ v)
    _ = _ := by simp [Fintype.card_perm, mul_assoc]

/-- The factorial-weighted sum over ordered finpartitions equals the ordinary
composition sum multiplied by the factorial of the total order. -/
theorem sum_orderedFinpartition_factorial_eq_sum_composition (a b : ℕ → ℝ) (m : ℕ) :
    (∑ c : OrderedFinpartition m, ((c.length.factorial : ℝ) * b c.length) *
      ∏ i, ((c.partSize i).factorial : ℝ) * a (c.partSize i)) =
    (m.factorial : ℝ) * ∑ c : Composition m, b c.length * ∏ i, a (c.blocksFun i) := by
  let A (j : ℕ) := if 0 < j ∧ j ≤ m then a j else 0
  let B (j : ℕ) := if j ≤ m then b j else 0
  have hA (j : ℕ) (hj : 0 < j) (hjm : j ≤ m) : A j = a j := ite_eq_left ⟨hj,hjm⟩
  have hB (j : ℕ) (hjm : j ≤ m) : B j = b j := ite_eq_left hjm
  let p := FormalMultilinearSeries.ofScalars ℝ A
  let q := FormalMultilinearSeries.ofScalars ℝ B
  let f := FormalMultilinearSeries.ofScalarsSum (E := ℝ) A
  let g := FormalMultilinearSeries.ofScalarsSum (E := ℝ) B
  have hF : HasFPowerSeriesOnBall f p 0 ⊤ := scalarSeries_hasFPowerSeriesOnBall A m
    (fun j hj => ite_eq_right (fun h => (Nat.not_le_of_lt hj) h.2))
  have hf₀ : f 0 = 0 := by
    simp [f, A]
  have hG₀ : HasFPowerSeriesOnBall g q 0 ⊤ := scalarSeries_hasFPowerSeriesOnBall B m
    (fun j hj => ite_eq_right (Nat.not_le_of_lt hj))
  have hG : HasFPowerSeriesOnBall g q (f 0) ⊤ := by simpa only [hf₀] using hG₀
  have hFaa := iteratedFDeriv_comp (n := (m : ℕ∞ω)) (i := m)
    hG.hasFPowerSeriesAt.analyticAt.contDiffAt hF.hasFPowerSeriesAt.analyticAt.contDiffAt le_rfl
  obtain ⟨_, hGF⟩ := hG.hasFPowerSeriesAt.comp hF.hasFPowerSeriesAt
  have hOne : (q.comp p) m (fun _ => 1) =
      ∑ c : Composition m, b c.length * ∏ i, a (c.blocksFun i) := by
    simp only [FormalMultilinearSeries.comp, sum_apply,
      FormalMultilinearSeries.compAlongComposition_apply]
    apply Finset.sum_congr rfl
    intro c _
    simp only [q, FormalMultilinearSeries.ofScalars, smul_apply,
      smul_eq_mul, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn,
      FormalMultilinearSeries.applyComposition_apply_prod, hB _ c.length_le]
    apply congrArg (b c.length * ·)
    apply Finset.prod_congr rfl
    intro i _
    simpa only [p, Function.comp_def, FormalMultilinearSeries.ofScalars_apply_eq, one_pow,
      smul_eq_mul, mul_one] using hA _ (c.one_le_blocksFun i) (c.blocksFun_le i)
  calc
    _ = iteratedFDeriv ℝ m (g ∘ f) 0 (fun _ => 1) := by
      rw [hFaa]
      simp only [FormalMultilinearSeries.taylorComp, sum_apply,
        FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
        OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries]
      apply Finset.sum_congr rfl
      intro c _
      rw [iteratedFDeriv_scalarSeries_apply hG, hB _ c.length_le]
      apply congrArg (((c.length.factorial : ℝ) * b c.length) * ·)
      apply Finset.prod_congr rfl
      intro i _
      rw [iteratedFDeriv_scalarSeries_apply hF, hA _ (c.partSize_pos i) (c.partSize_le i)]
      simp
    _ = _ := by
      rw [hGF.iteratedFDeriv_eq_sum_of_completeSpace]
      simp [hOne, Fintype.card_perm]

/-- Restricting to the nonlinear outer coefficients keeps exactly the terms
with at least two blocks on both sides. -/
theorem sum_orderedFinpartition_factorial_two_le_eq_sum_composition
    (a b : ℕ → ℝ) (m : ℕ) :
    (∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition m => 2 ≤ c.length),
      ((c.length.factorial : ℝ) * b c.length) *
        ∏ i, ((c.partSize i).factorial : ℝ) * a (c.partSize i)) =
    (m.factorial : ℝ) * ∑ c ∈ Finset.univ.filter (fun c : Composition m => 2 ≤ c.length),
      b c.length * ∏ i, a (c.blocksFun i) := by
  simpa only [Finset.sum_filter, mul_ite, ite_mul, mul_zero, zero_mul] using
    sum_orderedFinpartition_factorial_eq_sum_composition a (fun j => if 2 ≤ j then b j else 0) m

end Schauder.Analyticity
