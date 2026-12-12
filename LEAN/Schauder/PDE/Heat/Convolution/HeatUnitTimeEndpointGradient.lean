import Schauder.PDE.Heat.Convolution.HeatScalarSourceValueSegment
import Schauder.PDE.Heat.ScalarCutoff.HeatCutoffSourceFixedTimeGradient
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffDirectionalIncrement
import Schauder.PDE.Heat.Convolution.HeatPotentialSegmentDerivative

namespace Schauder

open MeasureTheory
open scoped NNReal Interval BigOperators

/-- Finitely many coordinate Hessian moments control every pair of directions. -/
private theorem exists_unitTime_directionalHessian_moment_bound (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ e d : Vec n,
      (∫ z : Vec n, ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) z e d‖) ≤
        L * ‖e‖ * ‖d‖ := by
  classical
  let ι := Fin (Module.finrank ℝ (Vec n))
  let b := Module.finBasis ℝ (Vec n)
  let a (i : ι) : ℝ := ‖(b.coord i).toContinuousLinearMap‖
  let J (z e d : Vec n) : ℝ := fderiv ℝ (fderiv ℝ (heatKernel 1)) z e d
  have ha (i : ι) : 0 ≤ a i := norm_nonneg _
  have hcoord (i : ι) (v : Vec n) : ‖b.coord i v‖ ≤ a i * ‖v‖ :=
    (b.coord i).toContinuousLinearMap.le_opNorm v
  have hrepr (v : Vec n) : (∑ i : ι, b.coord i v • b i) = v := b.sum_repr v
  have hleft (z e d : Vec n) :
      J z e d = ∑ i : ι, b.coord i e * J z (b i) d := by
    let T := fderiv ℝ (fderiv ℝ (heatKernel 1 : Vec n → ℝ)) z
    change T e d = ∑ i : ι, b.coord i e * T (b i) d
    conv_lhs => rw [← hrepr e, map_sum, ContinuousLinearMap.sum_apply]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hright (z e d : Vec n) :
      J z e d = ∑ j : ι, b.coord j d * J z e (b j) := by
    let T := fderiv ℝ (fderiv ℝ (heatKernel 1 : Vec n → ℝ)) z e
    change T d = ∑ j : ι, b.coord j d * T (b j)
    conv_lhs => rw [← hrepr d, map_sum]
    simp only [map_smul, smul_eq_mul]
  let G (z : Vec n) : ℝ :=
    ∑ i : ι, ∑ j : ι, (a i * a j) * ‖J z (b i) (b j)‖
  have hG₀ (z : Vec n) : 0 ≤ G z :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (ha i) (ha j)) (norm_nonneg _)
  have hJ (e d : Vec n) : Integrable (fun z => J z e d) :=
    integrable_heatKernel_directional_hessian (zero_lt_one : (0 : ℝ) < 1) e d
  have hG : Integrable G := by
    dsimp only [G]
    refine integrable_finsetSum _ fun i _ => ?_
    refine integrable_finsetSum _ fun j _ => ?_
    exact ((hJ (b i) (b j)).norm).const_mul (a i * a j)
  refine ⟨∫ z, G z, integral_nonneg hG₀, ?_⟩
  intro e d
  have hpoint (z : Vec n) : ‖J z e d‖ ≤ (‖e‖ * ‖d‖) * G z := by
    calc
      ‖J z e d‖ =
          ‖∑ i : ι, ∑ j : ι, (b.coord i e * b.coord j d) * J z (b i) (b j)‖ := by
        congr 1
        rw [hleft z e d]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hright z (b i) d, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      _ ≤ ∑ i : ι, ∑ j : ι, ‖(b.coord i e * b.coord j d) * J z (b i) (b j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i : ι, ∑ j : ι, (‖e‖ * ‖d‖) * ((a i * a j) * ‖J z (b i) (b j)‖) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simp only [norm_mul]
        calc
          _ ≤ ((a i * ‖e‖) * (a j * ‖d‖)) * ‖J z (b i) (b j)‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hcoord i e) (hcoord j d) (norm_nonneg _)
                (mul_nonneg (ha i) (norm_nonneg _))) (norm_nonneg _)
          _ = _ := by ring
      _ = (‖e‖ * ‖d‖) * G z := by simp only [G, Finset.mul_sum]
  calc
    (∫ z, ‖J z e d‖) ≤ ∫ z, (‖e‖ * ‖d‖) * G z :=
      integral_mono_ae (hJ e d).norm (hG.const_mul _)
        (Filter.Eventually.of_forall hpoint)
    _ = (∫ z, G z) * ‖e‖ * ‖d‖ := by rw [integral_const_mul]; ring

/-- At unit time, the gradient of a bounded integrable heat convolution has
uniform and Hölder bounds whose constant is independent of the target dimension. -/
theorem exists_heatConvolution_unitTime_gradient_bound
    (n : ℕ) (_hn : 1 ≤ n) (α : ℝ≥0) (_hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (w : Vec n → Vec m) (B : ℝ≥0),
      Integrable w →
      (∀ᵐ z ∂volume, ‖w z‖ ≤ (B : ℝ)) →
      ∃ D : Vec n → (Vec n →L[ℝ] Vec m),
        (∀ x, HasFDerivAt (fun y => ∫ z, heatKernel 1 (y - z) • w z) (D x) x) ∧
        (∀ x, ‖D x‖ ≤ ((C * B : ℝ≥0) : ℝ)) ∧
        HolderOnWith (C * B) α D (Metric.ball 0 (3 / 4)) := by
  obtain ⟨L, hL, hmoment⟩ := exists_unitTime_directionalHessian_moment_bound n
  let A : ℝ := ∫ z : Vec n, ‖fderiv ℝ (heatKernel 1) z‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  let C : ℝ≥0 := ⟨L + 2 * A, add_nonneg hL (mul_nonneg (by norm_num) hA)⟩
  have hLC : L ≤ (C : ℝ) := by
    change L ≤ L + 2 * A
    linarith only [hA]
  have hAC : A ≤ (C : ℝ) := by
    change A ≤ L + 2 * A
    linarith only [hL, hA]
  have h2AC : 2 * A ≤ (C : ℝ) := by
    change 2 * A ≤ L + 2 * A
    linarith only [hL]
  refine ⟨C, ?_⟩
  intro m w B hw hB
  have ht : (0 : ℝ) < 1 := zero_lt_one
  have hwₘ := hw.aestronglyMeasurable
  let H (x : Vec n) : Vec m := ∫ z, heatKernel 1 (x - z) • w z
  let F (x v z : Vec n) : Vec m := fderiv ℝ (heatKernel 1) (x - z) v • w z
  have hF (x v : Vec n) : Integrable (F x v) :=
    (integrable_and_norm_heatGradient_cutoffSource_fixedTime hwₘ hB B.coe_nonneg ht x v).1
  have hEval (x v : Vec n) : ‖∫ z, F x v z‖ ≤ ((B : ℝ) * A) * ‖v‖ := by
    have h := (integrable_and_norm_heatGradient_cutoffSource_fixedTime
      hwₘ hB B.coe_nonneg ht x v).2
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
  have hDnorm (x : Vec n) : ‖D x‖ ≤ (B : ℝ) * A :=
    (D x).opNorm_le_bound (mul_nonneg B.coe_nonneg hA) (hEval x)

  have hLip (x y : Vec n) : ‖D x - D y‖ ≤ ((B : ℝ) * L) * ‖x - y‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg B.coe_nonneg hL) (norm_nonneg _))
    intro v
    let e : Vec n := ‖x - y‖⁻¹ • (x - y)
    have he : ‖e‖ ≤ 1 := by
      change ‖‖x - y‖⁻¹ • (x - y)‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      by_cases h : ‖x - y‖ = 0
      · simp [h]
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
            hwₘ hB B.coe_nonneg ht x y v
      _ ≤ ((B : ℝ) * ‖x - y‖) * (L * ‖v‖) :=
        mul_le_mul_of_nonneg_left hQ (mul_nonneg B.coe_nonneg (norm_nonneg _))
      _ = _ := by ring
  have hDlip : LipschitzWith (B * ⟨L, hL⟩) D := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (D x) (D y) ≤ ((B : ℝ) * L) * dist x y
    simpa only [dist_eq_norm] using hLip x y

  have hseg (x y : Vec n) :
      H y - H x = ∫ θ in (0 : ℝ)..1, D (x + θ • (y - x)) (y - x) :=
    integral_heatKernel_scalarSource_sub_eq_gradient_segment ht x y B w hwₘ hB
  have hderiv (x : Vec n) : HasFDerivAt H (D x) x :=
    hasFDerivAt_of_unitSegment_integral_eq_sub n m Set.univ isOpen_univ H D
      hDlip.continuous.continuousOn (fun a _ b _ => hseg a b) (Set.mem_univ x)

  refine ⟨D, hderiv, ?_, ?_⟩
  · intro x
    rw [NNReal.coe_mul, mul_comm (C : ℝ)]
    exact (hDnorm x).trans (mul_le_mul_of_nonneg_left hAC B.coe_nonneg)
  have hdist (x y : Vec n) :
      dist (D x) (D y) ≤ ((C * B : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
    have hC₀ : 0 ≤ ((C * B : ℝ≥0) : ℝ) := (C * B).coe_nonneg
    have hαle : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
    by_cases hxy : dist x y ≤ 1
    · have hpow : dist x y ≤ dist x y ^ (α : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' (dist_nonneg : 0 ≤ dist x y)
            hxy α.coe_nonneg hαle
      have hK : (B : ℝ) * L ≤ ((C * B : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_mul, mul_comm (C : ℝ)]
        exact mul_le_mul_of_nonneg_left hLC B.coe_nonneg
      calc
        dist (D x) (D y) ≤ ((B : ℝ) * L) * dist x y := by
          simpa only [dist_eq_norm] using hLip x y
        _ ≤ ((C * B : ℝ≥0) : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_right hK dist_nonneg
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow hC₀
    · have hpow : 1 ≤ dist x y ^ (α : ℝ) :=
        Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) α.coe_nonneg
      calc
        dist (D x) (D y) ≤ ‖D x‖ + ‖D y‖ := by
          rw [dist_eq_norm]
          exact norm_sub_le _ _
        _ ≤ (B : ℝ) * A + (B : ℝ) * A := add_le_add (hDnorm x) (hDnorm y)
        _ = (2 * A) * (B : ℝ) := by ring
        _ ≤ ((C * B : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_mul]
          exact mul_le_mul_of_nonneg_right h2AC B.coe_nonneg
        _ = ((C * B : ℝ≥0) : ℝ) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow hC₀
  unfold HolderOnWith
  intros
  simp only [edist_nndist, ← ENNReal.coe_rpow_of_nonneg, α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist] using hdist _ _

end Schauder
