import Schauder.PDE.Heat.Convolution.HeatUnitTimeEndpointGradient
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffDirectionalIncrement
import Schauder.PDE.Heat.Hessian.HeatHessianMomentScaling

namespace Schauder

open MeasureTheory
open scoped NNReal Interval BigOperators

/-- Unit-time Hessian moments in source basis directions control all directional
moments, without introducing any target-space coordinates. -/
private theorem exists_endpoint_directionalHessian_moment_bound (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ e d : Vec n,
      (∫ z : Vec n, ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) z e d‖) ≤
        L * ‖e‖ * ‖d‖ := by
  classical
  let b : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
  let J (z e d : Vec n) : ℝ := fderiv ℝ (fderiv ℝ (heatKernel 1)) z e d
  have hcoord (i : Fin n) (v : Vec n) : ‖b.repr v i‖ ≤ ‖v‖ := by
    rw [Real.norm_eq_abs, b.repr_apply_apply]
    simpa only [b.orthonormal.norm_eq_one i, one_mul] using abs_real_inner_le_norm (b i) v
  have hleft (z e d : Vec n) :
      J z e d = ∑ i : Fin n, b.repr e i * J z (b i) d := by
    let T := fderiv ℝ (fderiv ℝ (heatKernel 1 : Vec n → ℝ)) z
    change T e d = ∑ i : Fin n, b.repr e i * T (b i) d
    conv_lhs => rw [← b.sum_repr e, map_sum, ContinuousLinearMap.sum_apply]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hright (z e d : Vec n) :
      J z e d = ∑ j : Fin n, b.repr d j * J z e (b j) := by
    let T := fderiv ℝ (fderiv ℝ (heatKernel 1 : Vec n → ℝ)) z e
    change T d = ∑ j : Fin n, b.repr d j * T (b j)
    conv_lhs => rw [← b.sum_repr d, map_sum]
    simp only [map_smul, smul_eq_mul]
  let G (z : Vec n) : ℝ := ∑ i : Fin n, ∑ j : Fin n, ‖J z (b i) (b j)‖
  have hG₀ (z : Vec n) : 0 ≤ G z :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (J z (b i) (b j))
  have hJ (e d : Vec n) : Integrable (fun z => J z e d) :=
    integrable_heatKernel_directional_hessian (zero_lt_one : (0 : ℝ) < 1) e d
  have hG : Integrable G := by
    dsimp only [G]
    refine integrable_finsetSum _ fun i _ => ?_
    refine integrable_finsetSum _ fun j _ => ?_
    exact (hJ (b i) (b j)).norm
  refine ⟨∫ z, G z, integral_nonneg hG₀, ?_⟩
  intro e d
  have hpoint (z : Vec n) : ‖J z e d‖ ≤ (‖e‖ * ‖d‖) * G z := by
    calc
      ‖J z e d‖ =
          ‖∑ i : Fin n, ∑ j : Fin n, (b.repr e i * b.repr d j) * J z (b i) (b j)‖ := by
        congr 1
        rw [hleft z e d]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hright z (b i) d, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(b.repr e i * b.repr d j) * J z (b i) (b j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (‖e‖ * ‖d‖) * ‖J z (b i) (b j)‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hcoord i e) (hcoord j d) (norm_nonneg _) (norm_nonneg _))
          (norm_nonneg _)
      _ = (‖e‖ * ‖d‖) * G z := by simp only [G, Finset.mul_sum]
  calc
    (∫ z, ‖J z e d‖) ≤ ∫ z, (‖e‖ * ‖d‖) * G z :=
      integral_mono_ae (hJ e d).norm (hG.const_mul _)
        (Filter.Eventually.of_forall hpoint)
    _ = (∫ z, G z) * ‖e‖ * ‖d‖ := by rw [integral_const_mul]; ring

/-- The gradient of the unit-time endpoint convolution is globally Lipschitz,
with a constant independent of the target dimension. -/
theorem norm_fderiv_heatConvolution_unitTime_sub_le (n : ℕ) (_hn : 1 ≤ n) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (U : Vec n → Vec m) (B : ℝ≥0),
      Integrable U →
      HasCompactSupport U →
      (∀ᵐ z ∂volume, ‖U z‖ ≤ (B : ℝ)) →
      ∀ x y : Vec n,
        ‖fderiv ℝ (fun p => ∫ z, heatKernel 1 (p - z) • U z) x -
          fderiv ℝ (fun p => ∫ z, heatKernel 1 (p - z) • U z) y‖ ≤
          (↑(C * B) : ℝ) * ‖x - y‖ := by
  obtain ⟨L, hL, hmoment⟩ := exists_endpoint_directionalHessian_moment_bound n
  refine ⟨⟨L, hL⟩, ?_⟩
  intro m U B hU _hcompact hB
  have ht : (0 : ℝ) < 1 := zero_lt_one
  have hUₘ := hU.aestronglyMeasurable
  let E (x : Vec n) : Vec m := ∫ z, heatKernel 1 (x - z) • U z
  let F (x v z : Vec n) : Vec m := fderiv ℝ (heatKernel 1) (x - z) v • U z
  let A : ℝ := ∫ z : Vec n, ‖fderiv ℝ (heatKernel 1) z‖
  have hF (x v : Vec n) : Integrable (F x v) :=
    (integrable_and_norm_heatGradient_cutoffSource_fixedTime hUₘ hB B.coe_nonneg ht x v).1
  have hEval (x v : Vec n) : ‖∫ z, F x v z‖ ≤ ((B : ℝ) * A) * ‖v‖ := by
    have h := (integrable_and_norm_heatGradient_cutoffSource_fixedTime
      hUₘ hB B.coe_nonneg ht x v).2
    rw [Real.sqrt_one, inv_one, mul_one] at h
    calc
      ‖∫ z, F x v z‖ ≤ (B : ℝ) * ‖v‖ * A := h
      _ = _ := by ring
  let T (x : Vec n) : Vec n →ₗ[ℝ] Vec m :=
    { toFun := fun v => ∫ z, F x v z
      map_add' := by
        intro u v
        change (∫ z, F x (u + v) z) = (∫ z, F x u z) + ∫ z, F x v z
        simp only [F, map_add, add_smul]
        exact integral_add (hF x u) (hF x v)
      map_smul' := by
        intro c v
        change (∫ z, F x (c • v) z) = c • (∫ z, F x v z)
        calc
          _ = ∫ z, c • F x v z := by
            simp only [F, map_smul, smul_smul, smul_eq_mul]
          _ = _ := integral_smul c _ }
  let D (x : Vec n) : Vec n →L[ℝ] Vec m :=
    (T x).mkContinuous ((B : ℝ) * A) (hEval x)
  have hLip (x y : Vec n) : ‖D x - D y‖ ≤ ((B : ℝ) * L) * ‖x - y‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg B.coe_nonneg hL) (norm_nonneg _))
    intro v
    let e : Vec n := ‖x - y‖⁻¹ • (x - y)
    have he : ‖e‖ ≤ 1 := by
      change ‖‖x - y‖⁻¹ • (x - y)‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      by_cases h : ‖x - y‖ = 0
      · simp only [h, mul_zero, zero_le_one]
      · rw [inv_mul_cancel₀ h]
    let Q : ℝ := ∫ z : Vec n, ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) z e v‖
    have hQ : Q ≤ L * ‖v‖ :=
      (hmoment e v).trans (mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hL) (norm_nonneg _))
    change ‖(∫ z, F x v z) - (∫ z, F y v z)‖ ≤
      (((B : ℝ) * L) * ‖x - y‖) * ‖v‖
    calc
      _ ≤ ((B : ℝ) * ‖x - y‖) * Q := by
        simpa only [F, Q, e, div_one] using
          norm_heatGradient_cutoffSource_sub_le_normalizedHessianMoment
            hUₘ hB B.coe_nonneg ht x y v
      _ ≤ ((B : ℝ) * ‖x - y‖) * (L * ‖v‖) :=
        mul_le_mul_of_nonneg_left hQ (mul_nonneg B.coe_nonneg (norm_nonneg _))
      _ = _ := by ring
  have hDlip : LipschitzWith (B * ⟨L, hL⟩) D := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (D x) (D y) ≤ ((B : ℝ) * L) * dist x y
    simpa only [dist_eq_norm] using hLip x y

  -- Identify D with the endpoint derivative using the unit-time segment identity.
  have hseg (x y : Vec n) :
      E y - E x = ∫ θ in (0 : ℝ)..1, D (x + θ • (y - x)) (y - x) :=
    integral_heatKernel_scalarSource_sub_eq_gradient_segment ht x y B U hUₘ hB
  have hderiv (x : Vec n) : HasFDerivAt E (D x) x :=
    hasFDerivAt_of_unitSegment_integral_eq_sub n m Set.univ isOpen_univ E D
      hDlip.continuous.continuousOn (fun a _ b _ => hseg a b) (Set.mem_univ x)
  intro x y
  change ‖fderiv ℝ E x - fderiv ℝ E y‖ ≤ (L * (B : ℝ)) * ‖x - y‖
  rw [(hderiv x).fderiv, (hderiv y).fderiv, mul_comm L (B : ℝ)]
  exact hLip x y

end Schauder
