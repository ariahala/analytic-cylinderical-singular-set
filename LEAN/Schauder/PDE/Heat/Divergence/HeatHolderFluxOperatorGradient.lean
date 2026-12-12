import Schauder.PDE.Heat.Divergence.HeatHolderFluxBasisGradientBounds

namespace Schauder

open MeasureTheory Set
open scoped BigOperators NNReal

private theorem flux_opNorm_le_of_basis_bounds {n m : ℕ}
    (A : Vec n →L[ℝ] Vec m) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ j : Fin n, ‖A (EuclideanSpace.basisFun (Fin n) ℝ j)‖ ≤ M) :
    ‖A‖ ≤ (n : ℝ) * M := by
  classical
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  refine A.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg n) hM) ?_
  intro v
  have hcoeff (j : Fin n) : ‖e.toBasis.repr v j‖ ≤ ‖v‖ := by
    change ‖e.repr v j‖ ≤ ‖v‖
    rw [e.repr_apply_apply, Real.norm_eq_abs]
    simpa only [e.orthonormal.norm_eq_one j, one_mul] using
      abs_real_inner_le_norm (e j) v
  have he (j : Fin n) : e.toBasis j = e j := by simp
  have hexpand : A v = ∑ j : Fin n, e.toBasis.repr v j • A (e j) := by
    have h := congrArg (fun w : Vec n => A w) (e.toBasis.sum_repr v)
    simpa only [map_sum, map_smul, he] using h.symm
  calc
    ‖A v‖ ≤ ∑ j : Fin n, ‖e.toBasis.repr v j • A (e j)‖ := by
      rw [hexpand]
      exact norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, M * ‖v‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, mul_comm M]
      exact mul_le_mul (hcoeff j) (hA j) (norm_nonneg _) (norm_nonneg v)
    _ = (n : ℝ) * M * ‖v‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]

/-- The square-time potential of a bounded Hölder flux has a derivative
with uniform size and Hölder bounds in operator norm on the three-quarter ball. -/
theorem exists_heatDivergence_squareTime_operator_gradient_bounds
    {n : ℕ} (hn : 1 ≤ n) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ {m : ℕ} (K B : ℝ≥0)
      (F : Fin n → Vec n → Vec m) (hF : ∀ i, HolderWith K α (F i))
      (hB : ∀ i z, ‖F i z‖ ≤ (B : ℝ)),
      let e := EuclideanSpace.basisFun (Fin n) ℝ
      let P (p : Vec n) :=
        ∫ s in Ioc (0 : ℝ) 1, (2 * s) • ∑ i : Fin n, ∫ z : Vec n,
          fderiv ℝ (heatKernel (s ^ 2)) (p - z) (e i) • F i z
      let Ω' := Metric.ball (0 : Vec n) (3 / 4)
      ∃ G : Vec n → (Vec n →L[ℝ] Vec m),
        (∀ x ∈ Ω', HasFDerivAt P (G x) x) ∧
        (∀ x ∈ Ω', ‖G x‖ ≤ ((C * K : ℝ≥0) : ℝ)) ∧
        HolderOnWith (C * K) α G Ω' := by
  obtain ⟨C, hC⟩ := exists_heatDivergence_squareTime_basis_gradient_bounds hn α hα hα₁
  refine ⟨(n : ℝ≥0) * C, ?_⟩
  intro m K B F hF hB e P Ω'
  obtain ⟨_, G, hG, _, _⟩ :=
    hasFDerivAt_heatDivergence_squareTime_potential hn α K B hα hα₁ F hF hB
  have hderiv (x : Vec n) : HasFDerivAt P (G x) x := hG x
  let M : ℝ := ((C * K : ℝ≥0) : ℝ)
  have hM : 0 ≤ M := (C * K).coe_nonneg
  have hconst : (n : ℝ) * M = ((((n : ℝ≥0) * C) * K : ℝ≥0) : ℝ) := by
    simp only [M, NNReal.coe_mul, NNReal.coe_natCast, mul_assoc]
  refine ⟨G, fun x _ => hderiv x, ?_, ?_⟩
  · intro x hx
    rw [← hconst]
    refine flux_opNorm_le_of_basis_bounds (G x) hM fun j => ?_
    have hj : ‖fderiv ℝ P x (e j)‖ ≤ M := (hC K B F hF hB j x x hx hx).1
    rw [(hderiv x).fderiv] at hj
    exact hj
  · intro x hx y hy
    have hdist : dist (G x) (G y) ≤
        ((((n : ℝ≥0) * C) * K : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      rw [dist_eq_norm (G x) (G y), dist_eq_norm x y, ← hconst, mul_assoc]
      have hr : 0 ≤ ‖x - y‖ ^ (α : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      refine flux_opNorm_le_of_basis_bounds (G x - G y) (mul_nonneg hM hr) fun j => ?_
      have hj : ‖(fderiv ℝ P x - fderiv ℝ P y) (e j)‖ ≤
          M * ‖x - y‖ ^ (α : ℝ) := (hC K B F hF hB j x y hx hy).2
      rw [(hderiv x).fderiv, (hderiv y).fderiv] at hj
      exact hj
    have hL : 0 ≤ ((((n : ℝ≥0) * C) * K : ℝ≥0) : ℝ) :=
      (((n : ℝ≥0) * C) * K).coe_nonneg
    simpa only [edist_dist, ENNReal.ofReal_mul hL, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) α.coe_nonneg] using
      ENNReal.ofReal_le_ofReal hdist

end Schauder
