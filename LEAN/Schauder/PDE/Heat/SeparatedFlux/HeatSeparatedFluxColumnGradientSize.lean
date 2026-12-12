import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxPotentialDerivative
import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxUnitTime

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators NNReal

/-- The spatial derivative of one separated flux column's unit-time potential
has an operator norm bound uniform in the column and target dimension. -/
theorem norm_fderiv_heatSeparatedFlux_column_le
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (i : Fin n) {δ : ℝ}, 0 < δ →
      ∀ {B : ℝ≥0} {F : Vec n → Vec m},
        AEStronglyMeasurable F volume →
        HasCompactSupport F →
        (∀ᵐ y ∂volume, ‖F y‖ ≤ (B : ℝ)) →
        (∀ᵐ y ∂volume.restrict (Metric.ball (0 : Vec n) (3 / 4 + δ)), F y = 0) →
        let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
        let P (x : Vec n) : Vec m :=
          ∫ t in Ioc (0 : ℝ) 1, ∫ y : Vec n,
            fderiv ℝ (heatKernel t) (x - y) (e i) • F y
        ∀ x ∈ Metric.ball (0 : Vec n) (3 / 4),
          ‖fderiv ℝ P x‖ ≤ (C : ℝ) * (B : ℝ) / δ ^ 2 := by
  let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
  let M (k j : Fin n) : ℝ :=
    ∫ z : Vec n, ‖(fderiv ℝ (fderiv ℝ (heatKernel 1)) z (e j)) (e k)‖ * ‖z‖ ^ 2
  have hM (k j : Fin n) : 0 ≤ M k j :=
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hrow (k : Fin n) : 0 ≤ ∑ j : Fin n, M k j :=
    Finset.sum_nonneg fun j _ => hM k j
  let C : ℝ≥0 := ⟨∑ k : Fin n, ∑ j : Fin n, M k j,
    Finset.sum_nonneg fun k _ => hrow k⟩
  refine ⟨C, ?_⟩
  intro m i δ hδ B F hF hcompact hB hzero
  let P (x : Vec n) : Vec m :=
    ∫ t in Ioc (0 : ℝ) 1, ∫ y : Vec n,
      fderiv ℝ (heatKernel t) (x - y) (e i) • F y
  change ∀ x ∈ Metric.ball (0 : Vec n) (3 / 4),
    ‖fderiv ℝ P x‖ ≤ (C : ℝ) * (B : ℝ) / δ ^ 2
  have hzero' : ∀ᵐ y ∂volume,
      y ∈ Metric.ball (0 : Vec n) (3 / 4 + δ) → F y = 0 :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 hzero
  have hsep (b : Vec n) (hb : b ∈ Metric.ball (0 : Vec n) (3 / 4)) :
      ∀ᵐ y ∂volume.restrict {y : Vec n | ‖b - y‖ < δ}, F y = 0 := by
    have hnear : MeasurableSet {y : Vec n | ‖b - y‖ < δ} :=
      (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const).measurableSet
    refine (ae_restrict_iff' hnear).2 ?_
    filter_upwards [hzero'] with y hy hynear
    apply hy
    have hb' : ‖b‖ < (3 / 4 : ℝ) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hb
    change ‖b - y‖ < δ at hynear
    have htri : ‖y‖ ≤ ‖b‖ + ‖b - y‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le b (b - y)
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [hb', hynear, htri]
  intro x hx
  obtain ⟨L, hL, hval⟩ := hasFDerivAt_heatSeparatedFlux_unitTime_potential
    hn (0 : Vec n) (3 / 4) i hδ hF hcompact hB hsep x hx
  have hP : HasFDerivAt P L x := hL
  have hcol (j : Fin n) : ‖L (e j)‖ ≤ ((B : ℝ) / δ ^ 2) * M i j := by
    rw [hval j]
    exact (integrableOn_and_norm_integral_heatHessian_separatedFlux_unitTime
      B.coe_nonneg hδ hF hB hzero x x (e j) (e i) hx hx).2.2.1
  have hcoord (v : Vec n) (j : Fin n) : ‖e.repr v j‖ ≤ ‖v‖ := by
    rw [e.repr_apply_apply]
    simpa only [e.orthonormal.norm_eq_one j, one_mul] using
      (norm_inner_le_norm (𝕜 := ℝ) (e j) v)
  have hsum : (∑ j : Fin n, M i j) ≤ (C : ℝ) := by
    change (∑ j : Fin n, M i j) ≤ ∑ k : Fin n, ∑ j : Fin n, M k j
    exact Finset.single_le_sum (fun k _ => hrow k) (Finset.mem_univ i)
  have hfactor : 0 ≤ (B : ℝ) / δ ^ 2 := div_nonneg B.coe_nonneg (sq_nonneg δ)
  rw [hP.fderiv]
  refine L.opNorm_le_bound
    (div_nonneg (mul_nonneg C.coe_nonneg B.coe_nonneg) (sq_nonneg δ)) fun v => ?_
  have hexpand : L v = ∑ j : Fin n, e.repr v j • L (e j) := by
    calc
      L v = L (∑ j : Fin n, e.repr v j • e j) :=
        congrArg (fun w => L w) (e.sum_repr v).symm
      _ = _ := by simp only [map_sum, map_smul]
  calc
    ‖L v‖ ≤ ∑ j : Fin n, ‖e.repr v j • L (e j)‖ := by
      rw [hexpand]
      exact norm_sum_le _ _
    _ ≤ ∑ j : Fin n, ‖v‖ * (((B : ℝ) / δ ^ 2) * M i j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul]
      exact mul_le_mul (hcoord v j) (hcol j) (norm_nonneg _) (norm_nonneg _)
    _ = ‖v‖ * (((B : ℝ) / δ ^ 2) * ∑ j : Fin n, M i j) := by
      simp only [Finset.mul_sum]
    _ ≤ ‖v‖ * (((B : ℝ) / δ ^ 2) * (C : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hfactor) (norm_nonneg _)
    _ = ((C : ℝ) * (B : ℝ) / δ ^ 2) * ‖v‖ := by ring

end Schauder
