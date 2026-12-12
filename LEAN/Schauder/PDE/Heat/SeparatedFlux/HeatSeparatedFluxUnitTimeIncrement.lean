import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxUnitTime
import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxHessianIncrement
import Schauder.PDE.Heat.Kernel.HeatThirdDirectionalMomentScaling
import Schauder.PDE.Heat.Hessian.HeatHessianSegmentMomentBound

namespace Schauder

open Filter MeasureTheory Set intervalIntegral
open scoped BigOperators ENNReal NNReal

private theorem ae_zero_on_enlarged_ball_of_locally_ae_zero
    {n m : ℕ} {δ : ℝ} (hδ : 0 < δ) {F : Vec n → Vec m}
    (hzero : ∀ z ∈ Metric.ball (0 : Vec n) (3 / 4),
      ∀ᵐ y ∂volume.restrict {y : Vec n | ‖z - y‖ < δ}, F y = 0) :
    ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Vec n) (3 / 4 + δ)), F y = 0 := by
  let r : ℝ := 3 / 4
  have hr : 0 < r := by norm_num [r]
  have hR : 0 < r + δ := add_pos hr hδ
  obtain ⟨S, hS, hD⟩ := TopologicalSpace.exists_countable_dense (α := Vec n)
  letI : Countable S := hS.to_subtype
  have hlocal (c : S) : ∀ᵐ y ∂(volume : Measure (Vec n)),
      (c : Vec n) ∈ Metric.ball (0 : Vec n) r → ‖(c : Vec n) - y‖ < δ → F y = 0 := by
    by_cases hc : (c : Vec n) ∈ Metric.ball (0 : Vec n) r
    · have hnear : MeasurableSet {y : Vec n | ‖(c : Vec n) - y‖ < δ} :=
        (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const).measurableSet
      filter_upwards [(ae_restrict_iff' hnear).1 (hzero c hc)] with y hy _ hynear
      exact hy hynear
    · exact Eventually.of_forall fun _ hy => (hc hy).elim
  refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 ?_
  filter_upwards [ae_all_iff.2 hlocal] with y hy hyball
  have hyR : ‖y‖ < r + δ := by
    simpa only [Metric.mem_ball, dist_zero_right] using hyball
  let b : Vec n := (r / (r + δ)) • y
  have hb : ‖b‖ < r := by
    change ‖(r / (r + δ)) • y‖ < r
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hR.le)]
    calc
      _ < (r / (r + δ)) * (r + δ) :=
        mul_lt_mul_of_pos_left hyR (div_pos hr hR)
      _ = r := div_mul_cancel₀ _ hR.ne'
  have hby_eq : b - y = (-(δ / (r + δ))) • y := by
    calc
      b - y = (r / (r + δ) - 1) • y := by simp only [b, sub_smul, one_smul]
      _ = _ := by
        congr 1
        field_simp [hR.ne'] <;> ring
  have hby : ‖b - y‖ < δ := by
    rw [hby_eq, neg_smul, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg hδ.le hR.le)]
    calc
      _ < (δ / (r + δ)) * (r + δ) :=
        mul_lt_mul_of_pos_left hyR (div_pos hδ hR)
      _ = δ := div_mul_cancel₀ _ hR.ne'
  let ε := min (r - ‖b‖) (δ - ‖b - y‖)
  have hε : 0 < ε := lt_min (sub_pos.mpr hb) (sub_pos.mpr hby)
  obtain ⟨c, hc, hcb⟩ := (Metric.mem_closure_iff.1 (hD b)) ε hε
  have hcb' : ‖c - b‖ < ε := by
    first
    | simpa only [dist_eq_norm] using hcb
    | simpa only [dist_comm b c, dist_eq_norm] using hcb
  have hc_norm : ‖c‖ ≤ ‖c - b‖ + ‖b‖ := by
    simpa only [sub_add_cancel] using norm_add_le (c - b) b
  have hcy_norm : ‖c - y‖ ≤ ‖c - b‖ + ‖b - y‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (c - b) (b - y)
  apply hy ⟨c, hc⟩
  · rw [Metric.mem_ball, dist_zero_right]
    exact hc_norm.trans_lt (by
      have h := hcb'.trans_le (min_le_left (r - ‖b‖) (δ - ‖b - y‖))
      linarith only [h])
  · exact hcy_norm.trans_lt (by
      have h := hcb'.trans_le (min_le_right (r - ‖b‖) (δ - ‖b - y‖))
      linarith only [h])

private noncomputable def separatedFluxThirdMoment {n : ℕ} (d p q : Vec n) : ℝ :=
  ∫ z : Vec n, ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z) d) p q‖ * ‖z‖ ^ 2

private theorem separatedFluxThirdMoment_nonneg {n : ℕ} (d p q : Vec n) :
    0 ≤ separatedFluxThirdMoment d p q :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)

private theorem separatedFluxThirdMoment_le_basis_sum {n : ℕ} (d p q : Vec n) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    separatedFluxThirdMoment d p q ≤
      ‖d‖ * ∑ k : Fin n, separatedFluxThirdMoment (e k) p q := by
  intro e
  classical
  let T (z : Vec n) : Vec n →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ q).comp
      ((ContinuousLinearMap.apply ℝ (Vec n →L[ℝ] ℝ) p).comp
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (heatKernel 1))) z))
  have hi (a : Vec n) : Integrable (fun z : Vec n => ‖T z a‖ * ‖z‖ ^ 2) := by
    have h := integrable_norm_heatKernel_third_directional_mul_rpow
      (by norm_num : (0 : ℝ) < 1) (2 : ℝ≥0) a p q
    change Integrable (fun z : Vec n => ‖T z a‖ * ‖z‖ ^ ((2 : ℝ≥0) : ℝ)) at h
    have htwo : ((2 : ℝ≥0) : ℝ) = (2 : ℝ) := by norm_num
    simpa only [htwo, Real.rpow_two] using h
  have hcoeff (k : Fin n) : ‖e.repr d k‖ ≤ ‖d‖ := by
    calc
      _ ≤ ‖e.repr d‖ := by
        first
        | exact PiLp.norm_apply_le _ _
        | exact EuclideanSpace.norm_apply_le _ _
        | exact PiLp.norm_apply_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ _
      _ = ‖d‖ := e.repr.norm_map d
  let g (k : Fin n) (z : Vec n) : ℝ := ‖d‖ * (‖T z (e k)‖ * ‖z‖ ^ 2)
  have hg (k : Fin n) : Integrable (g k) := (hi (e k)).const_mul _
  have hsum_i (s : Finset (Fin n)) :
      Integrable (fun z : Vec n => ∑ k ∈ s, g k z) ∧
        (∫ z : Vec n, ∑ k ∈ s, g k z) = ∑ k ∈ s, ∫ z : Vec n, g k z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      refine ⟨(hg k).add ih.1, ?_⟩
      rw [MeasureTheory.integral_add (hg k) ih.1, ih.2]
  have hdom (z : Vec n) : ‖T z d‖ * ‖z‖ ^ 2 ≤ ∑ k : Fin n, g k z := by
    have hrepr : T z d = ∑ k : Fin n, e.repr d k * T z (e k) := by
      calc
        T z d = T z (∑ k : Fin n, e.repr d k • e k) :=
          congrArg (fun a => T z a) (e.sum_repr d).symm
        _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
    have hn : ‖T z d‖ ≤ ∑ k : Fin n, ‖d‖ * ‖T z (e k)‖ := by
      rw [hrepr]
      calc
        _ ≤ ∑ k : Fin n, ‖e.repr d k * T z (e k)‖ := norm_sum_le _ _
        _ ≤ _ := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hcoeff k) (norm_nonneg _)
    calc
      _ ≤ (∑ k : Fin n, ‖d‖ * ‖T z (e k)‖) * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      _ = _ := by rw [Finset.sum_mul]; simp only [g, mul_assoc]
  calc
    separatedFluxThirdMoment d p q ≤ ∫ z : Vec n, ∑ k : Fin n, g k z :=
      integral_mono_ae (hi d) (hsum_i Finset.univ).1 (Eventually.of_forall hdom)
    _ = ∑ k : Fin n, ∫ z : Vec n, g k z := (hsum_i Finset.univ).2
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact MeasureTheory.integral_const_mul _ _

/-- Each coordinate of the time-integrated heat Hessian of a bounded separated
flux is Lipschitz on the interior ball, with a constant uniform in the target
dimension. -/
theorem norm_heatHessian_separatedFlux_unitTime_increment (n : ℕ) :
    ∃ C : ℝ≥0, ∀ {m : ℕ} {B : ℝ≥0} {δ : ℝ}, 0 < δ →
      ∀ {F : Vec n → Vec m}, AEStronglyMeasurable F volume →
        (∀ᵐ y ∂volume, ‖F y‖ ≤ (B : ℝ)) →
        (∀ z ∈ Metric.ball (0 : Vec n) (3 / 4),
          ∀ᵐ y ∂volume.restrict {y : Vec n | ‖z - y‖ < δ}, F y = 0) →
        ∀ (i j : Fin n) (x x' : Vec n),
          x ∈ Metric.ball (0 : Vec n) (3 / 4) →
          x' ∈ Metric.ball (0 : Vec n) (3 / 4) →
          let e := EuclideanSpace.basisFun (Fin n) ℝ
          let H (b : Vec n) (t : ℝ) : Vec m :=
            ∫ y : Vec n,
              ((fderiv ℝ (fderiv ℝ (heatKernel t)) (b - y) (e i)) (e j)) • F y
          ‖(∫ t in Ioc (0 : ℝ) 1, H x' t) - (∫ t in Ioc (0 : ℝ) 1, H x t)‖ ≤
            (C : ℝ) * (B : ℝ) / δ ^ 2 * ‖x' - x‖ := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let M (i j : Fin n) : ℝ := ∑ k : Fin n, separatedFluxThirdMoment (e k) (e i) (e j)
  have hM (i j : Fin n) : 0 ≤ M i j :=
    Finset.sum_nonneg fun k _ => separatedFluxThirdMoment_nonneg (e k) (e i) (e j)
  let S : ℝ := ∑ i : Fin n, ∑ j : Fin n, M i j
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM i j
  refine ⟨⟨2 * S, mul_nonneg (by norm_num) hS⟩, ?_⟩
  intro m B δ hδ F hF hB hzero i j x x' hx hx'
  dsimp only
  let H (b : Vec n) (t : ℝ) : Vec m :=
    ∫ y : Vec n, ((fderiv ℝ (fderiv ℝ (heatKernel t)) (b - y) (e i)) (e j)) • F y
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let d := x' - x
  have hMS : M i j ≤ S := by
    have hj : M i j ≤ ∑ k : Fin n, M i k :=
      Finset.single_le_sum (fun k _ => hM i k) (Finset.mem_univ j)
    have hi : (∑ k : Fin n, M i k) ≤ S :=
      Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => hM l k)
        (Finset.mem_univ i)
    exact hj.trans hi
  have hmoment : separatedFluxThirdMoment d (e i) (e j) ≤ ‖d‖ * S :=
    (separatedFluxThirdMoment_le_basis_sum d (e i) (e j)).trans
      (mul_le_mul_of_nonneg_left hMS (norm_nonneg d))
  have hlarge := ae_zero_on_enlarged_ball_of_locally_ae_zero hδ hzero
  have hunit := integrableOn_and_norm_integral_heatHessian_separatedFlux_unitTime
    B.coe_nonneg hδ hF hB hlarge x x' (e i) (e j) hx hx'
  have hxI : Integrable (H x) μ := hunit.1
  have hx'I : Integrable (H x') μ := hunit.2.1
  have hseg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ y ∂volume.restrict {y : Vec n | ‖x + s • (x' - x) - y‖ < δ}, F y = 0 := by
    apply hzero
    have hc : Convex ℝ (Metric.ball (0 : Vec n) (3 / 4)) := convex_ball _ _
    have hcenter : x + s • (x' - x) = (1 - s) • x + s • x' := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hcenter]
    exact hc hx hx' (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)

  have hn : 1 ≤ n := by have := i.isLt; omega
  let A : ℝ := (B : ℝ) / δ ^ 2 * (‖d‖ * S)
  have hdom : ∀ᵐ t ∂μ, ‖H x' t - H x t‖ ≤ A * t ^ (-(1 / 2 : ℝ)) := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    calc
      _ ≤ (B : ℝ) / δ ^ 2 * t ^ (-(1 / 2 : ℝ)) *
          separatedFluxThirdMoment d (e i) (e j) :=
        norm_heatHessian_separatedFlux_increment_fixedTime hn ht.1 x x' (e i) (e j)
          hδ hF hB hseg
      _ ≤ (B : ℝ) / δ ^ 2 * t ^ (-(1 / 2 : ℝ)) * (‖d‖ * S) :=
        mul_le_mul_of_nonneg_left hmoment
          (mul_nonneg (div_nonneg B.coe_nonneg (sq_nonneg δ)) (Real.rpow_nonneg ht.1.le _))
      _ = _ := by dsimp only [A]; ring
  have hrpow : (∫ t : ℝ, t ^ (-(1 / 2 : ℝ)) ∂μ) = 2 := by
    change (∫ t in Ioc (0 : ℝ) 1, t ^ (-(1 / 2 : ℝ))) = 2
    rw [← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    have he : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [he, Real.one_rpow, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    norm_num
  have hrpow_i : Integrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) μ := by
    by_contra h
    rw [integral_undef h] at hrpow
    norm_num at hrpow
  change ‖(∫ t : ℝ, H x' t ∂μ) - (∫ t : ℝ, H x t ∂μ)‖ ≤
    (2 * S) * (B : ℝ) / δ ^ 2 * ‖d‖
  rw [← MeasureTheory.integral_sub hx'I hxI]
  calc
    _ ≤ ∫ t : ℝ, ‖H x' t - H x t‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, A * t ^ (-(1 / 2 : ℝ)) ∂μ :=
      integral_mono_ae (hx'I.sub hxI).norm (hrpow_i.const_mul A) hdom
    _ = A * 2 := by rw [MeasureTheory.integral_const_mul, hrpow]
    _ = _ := by dsimp only [A]; ring

end Schauder
