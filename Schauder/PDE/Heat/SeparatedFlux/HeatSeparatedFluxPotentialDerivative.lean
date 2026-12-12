import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxUnitTime
import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxHessianBound
import Schauder.PDE.Heat.ScalarCutoff.HeatCutoffSourceFixedTimeGradient
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff NNReal RealInnerProductSpace Topology

private theorem separatedPotential_parametric_integral
    {E G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [MeasurableSpace A] {μ : Measure A} {x : E} {s : Set E}
    {f : E → A → G} {f' : E → A → E →L[ℝ] G} {bound : A → ℝ}
    (hs : s ∈ 𝓝 x)
    (hm : ∀ᶠ b in 𝓝 x, AEStronglyMeasurable (f b) μ)
    (hi : Integrable (f x) μ)
    (hm' : AEStronglyMeasurable (f' x) μ)
    (hb : ∀ᵐ a ∂μ, ∀ b ∈ s, ‖f' b a‖ ≤ bound a)
    (hb_i : Integrable bound μ)
    (hd : ∀ᵐ a ∂μ, ∀ b ∈ s, HasFDerivAt (fun v => f v a) (f' b a) b) :
    Integrable (f' x) μ ∧
      HasFDerivAt (fun b => ∫ a, f b a ∂μ) (∫ a, f' x a ∂μ) x := by
  have hfi : Integrable (f' x) μ :=
    hb_i.mono' hm' (hb.mono fun a ha => ha x (mem_of_mem_nhds hs))
  exact ⟨hfi, hasFDerivAt_integral_of_dominated_of_fderiv_le hs hm hi hm' hb hb_i hd⟩

private theorem separatedPotential_fixedSpace
    {n m : ℕ} {F : Vec n → Vec m} {B : ℝ≥0}
    (hF : AEStronglyMeasurable F volume) (hcompact : HasCompactSupport F)
    (hB : ∀ᵐ y ∂volume, ‖F y‖ ≤ (B : ℝ))
    (k : Vec n → ℝ) (k' : Vec n → Vec n →L[ℝ] ℝ)
    (hk : Continuous k) (hk' : Continuous k') (hd : ∀ z, HasFDerivAt k (k' z) z)
    (b : Vec n) (hi : Integrable (fun y => k (b - y) • F y)) :
    ∃ L : Vec n →L[ℝ] Vec m, HasFDerivAt (fun v => ∫ y, k (v - y) • F y) L b ∧
      ∀ v, L v = ∫ y, k' (b - y) v • F y := by
  let K : Set (Vec n) := tsupport F
  have hK : IsCompact K := hcompact
  let ν : Measure (Vec n) := volume.restrict K
  letI : IsFiniteMeasure ν := ⟨by
    rw [show ν = volume.restrict K from rfl, Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hFν : AEStronglyMeasurable F ν := hF.mono_measure Measure.restrict_le_self
  have hBν : ∀ᵐ y ∂ν, ‖F y‖ ≤ (B : ℝ) := ae_mono Measure.restrict_le_self hB
  have hrestrict (A : Vec n → ℝ) :
      (∫ y : Vec n, A y • F y ∂ν) = ∫ y : Vec n, A y • F y := by
    rw [show ν = volume.restrict K from rfl, ← integral_indicator hK.measurableSet]
    apply congrArg (fun f : Vec n → Vec m => ∫ y, f y)
    funext y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
    · have hz : F y = 0 := by
        by_contra h
        exact hy (subset_closure h)
      rw [indicator_of_notMem hy, hz, smul_zero]
  let f (v y : Vec n) : Vec m := k (v - y) • F y
  let f' (v y : Vec n) := (k' (v - y)).smulRight (F y)
  let s := Metric.closedBall b 1
  have hm (v : Vec n) : AEStronglyMeasurable (f v) ν :=
    (hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hFν
  have hm' : AEStronglyMeasurable (f' b) ν := by
    have hcK : Continuous (fun y : Vec n => k' (b - y)) :=
      hk'.comp (continuous_const.sub continuous_id)
    have hpair := (hcK.aestronglyMeasurable (μ := ν)).prodMk hFν
    have hc : Continuous (fun z : (Vec n →L[ℝ] ℝ) × Vec m =>
        ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec m) z.1 z.2) :=
      ((ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec m)).continuous.comp
        continuous_fst).clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable hpair
  have hcont : Continuous (fun zy : Vec n × Vec n => ‖k' (zy.1 - zy.2)‖) :=
    hk'.norm.comp (continuous_fst.sub continuous_snd)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall b 1).prod hK |>.image hcont).bddAbove
  have hb : ∀ᵐ y ∂ν, ∀ v ∈ s, ‖f' v y‖ ≤ max M 0 * (B : ℝ) := by
    filter_upwards [hBν, ae_restrict_mem hK.measurableSet] with y hy hyK v hv
    have hJ : ‖k' (v - y)‖ ≤ max M 0 :=
      (hM ⟨(v, y), ⟨hv, hyK⟩, rfl⟩).trans (le_max_left _ _)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (le_max_right _ _) B.coe_nonneg)
      fun w => ?_
    change ‖k' (v - y) w • F y‖ ≤ _
    rw [norm_smul]
    calc
      _ ≤ (‖k' (v - y)‖ * ‖w‖) * ‖F y‖ :=
        mul_le_mul_of_nonneg_right ((k' (v - y)).le_opNorm w) (norm_nonneg _)
      _ = (‖k' (v - y)‖ * ‖F y‖) * ‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hJ hy (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)
  have hder (y v : Vec n) : HasFDerivAt (fun w => f w y) (f' v y) v := by
    have hsub : HasFDerivAt (fun w : Vec n => w - y) (ContinuousLinearMap.id ℝ _) v :=
      (hasFDerivAt_id v).sub_const y
    have h := (hd (v - y)).comp v hsub
    rw [ContinuousLinearMap.comp_id] at h
    exact h.smul_const (F y)
  obtain ⟨hint, hderiv⟩ := separatedPotential_parametric_integral
    (f := f) (f' := f') (Metric.closedBall_mem_nhds b zero_lt_one)
    (Eventually.of_forall hm) hi.integrableOn hm' hb
    (integrable_const _) (ae_of_all _ fun y v _ => hder y v)
  refine ⟨∫ y, f' b y ∂ν, ?_, ?_⟩
  · have heq : (fun v => ∫ y, f v y ∂ν) = fun v => ∫ y, k (v - y) • F y :=
      funext fun v => hrestrict _
    rwa [heq] at hderiv
  · intro v
    rw [ContinuousLinearMap.integral_apply hint v]
    exact hrestrict (fun y => k' (b - y) v)

/-- The positive heat-gradient potential of one separated flux column has
the time-integrated directional Hessian as its spatial derivative. -/
theorem hasFDerivAt_heatSeparatedFlux_unitTime_potential
    {n m : ℕ} (hn : 1 ≤ n) (c : Vec n) (r : ℝ) (i : Fin n)
    {δ : ℝ} (hδ : 0 < δ) {B : ℝ≥0} {F : Vec n → Vec m}
    (hF : AEStronglyMeasurable F volume) (hcompact : HasCompactSupport F)
    (hB : ∀ᵐ y ∂volume, ‖F y‖ ≤ (B : ℝ))
    (hsep : ∀ x ∈ Metric.ball c r,
      ∀ᵐ y ∂volume.restrict {y : Vec n | ‖x - y‖ < δ}, F y = 0) :
    let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
    let P (x : Vec n) : Vec m :=
      ∫ t in Ioc (0 : ℝ) 1, ∫ y : Vec n,
        fderiv ℝ (heatKernel t) (x - y) (e i) • F y
    ∀ x ∈ Metric.ball c r, ∃ L : Vec n →L[ℝ] Vec m,
      HasFDerivAt P L x ∧ ∀ j : Fin n,
        L (e j) = ∫ t in Ioc (0 : ℝ) 1, ∫ y : Vec n,
          ((fderiv ℝ (fderiv ℝ (heatKernel t)) (x - y) (e j)) (e i)) • F y := by
  letI : NeZero n := ⟨by omega⟩
  let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let G (t : ℝ) (z : Vec n) := fderiv ℝ (heatKernel t) z
  let J (t : ℝ) (z : Vec n) : Vec n →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (G t) z)
  let U (b : Vec n) (t : ℝ) : Vec m :=
    ∫ y : Vec n, G t (b - y) (e i) • F y
  let H (b : Vec n) (t : ℝ) (j : Fin n) : Vec m :=
    ∫ y : Vec n, J t (b - y) (e j) • F y
  let a (t : ℝ) : ℝ := (Real.sqrt t)⁻¹
  have hgauss : ContDiff ℝ 2 (heatGaussian : Vec n → ℝ) := by
    change ContDiff ℝ 2 (fun z : Vec n => Real.exp (-(‖z‖ ^ 2) / 4))
    exact Real.contDiff_exp.comp ((contDiff_id.norm_sq ℝ).neg.div_const 4)
  let C : ℝ := (∫ z : Vec n, heatGaussian z)⁻¹
  have hunit : (heatKernel 1 : Vec n → ℝ) = fun z => C * heatGaussian z := by
    funext z
    simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul, C]
  have hkernel (t : ℝ) : (heatKernel t : Vec n → ℝ) =
      fun z => a t ^ n * heatKernel 1 (a t • z) := by
    funext z
    rw [hunit]
    simp only [heatKernel, a, C, mul_inv_rev, inv_pow]
    ring
  have hsmooth (t : ℝ) : ContDiff ℝ 2 (heatKernel t : Vec n → ℝ) := by
    have hu : ContDiff ℝ 2 (heatKernel 1 : Vec n → ℝ) := by
      rw [hunit]
      exact contDiff_const.mul hgauss
    rw [hkernel t]
    exact contDiff_const.mul (hu.comp (contDiff_id.const_smul (a t)))
  have hGdiff (t : ℝ) : ContDiff ℝ 1 (G t) :=
    (hsmooth t).fderiv_right (by norm_num)
  have hGcont (t : ℝ) : Continuous (G t) := (hGdiff t).continuous
  have hJcont (t : ℝ) : Continuous (J t) := by
    change Continuous (fun z => (ContinuousLinearMap.apply ℝ ℝ (e i)).comp
      (fderiv ℝ (G t) z))
    have hc := (hGdiff t).continuous_fderiv one_ne_zero
    fun_prop
  have hGscale (t : ℝ) (z : Vec n) :
      G t z = (a t ^ n * a t) • G 1 (a t • z) := by
    let D : Vec n →L[ℝ] Vec n := a t • ContinuousLinearMap.id ℝ (Vec n)
    have hd := (((hsmooth 1).differentiable (by norm_num) (D z)).hasFDerivAt.comp z
      D.hasFDerivAt).const_mul (a t ^ n)
    change HasFDerivAt (fun w : Vec n => a t ^ n * heatKernel 1 (a t • w)) _ z at hd
    change fderiv ℝ (heatKernel t) z = _
    rw [hkernel t, hd.fderiv]
    ext v
    simp only [D, G, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      smul_apply, map_smul, smul_smul]
  have hcoord (v : Vec n) (j : Fin n) : ‖e.toBasis.repr v j‖ ≤ ‖v‖ := by
    change ‖e.repr v j‖ ≤ ‖v‖
    rw [e.repr_apply_apply]
    simpa only [e.orthonormal.norm_eq_one j, one_mul] using
      (norm_inner_le_norm (𝕜 := ℝ) (e j) v)
  have hUspace (b : Vec n) (t : ℝ) (ht : 0 < t) :
      Integrable (fun y : Vec n => G t (b - y) (e i) • F y) ∧
        ‖U b t‖ ≤ ((B : ℝ) * (∫ z : Vec n, ‖G 1 z‖)) * t ^ (-(1 / 2 : ℝ)) := by
    obtain ⟨hi, hb⟩ := integrable_and_norm_heatGradient_cutoffSource_fixedTime
      hF hB B.coe_nonneg ht b (e i)
    refine ⟨hi, hb.trans_eq ?_⟩
    rw [e.orthonormal.norm_eq_one, mul_one, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    ring
  have htimeMeas (b : Vec n) (Q : Vec n → ℝ) (hQ : Continuous Q)
      (p : ℝ → ℝ) (hp : Measurable p) (V : ℝ → Vec m)
      (hV : ∀ t > 0, V t = ∫ y : Vec n, (p t * Q (a t • (b - y))) • F y) :
      AEStronglyMeasurable V μ := by
    let A : Vec n → Vec m := hF.mk F
    have ha : Measurable a := Real.continuous_sqrt.measurable.inv
    have hcoeff : Measurable (fun ty : ℝ × Vec n =>
        p ty.1 * Q (a ty.1 • (b - ty.2))) :=
      (hp.comp measurable_fst).mul (hQ.measurable.comp
        ((ha.comp measurable_fst).smul (measurable_const.sub measurable_snd)))
    have hs : StronglyMeasurable (fun ty : ℝ × Vec n =>
        (p ty.1 * Q (a ty.1 • (b - ty.2))) • A ty.2) :=
      hcoeff.stronglyMeasurable.smul (hF.stronglyMeasurable_mk.comp_measurable measurable_snd)
    refine (hs.integral_prod_right' (ν := (volume : Measure (Vec n)))).aestronglyMeasurable.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
    rw [hV t ht.1]
    apply integral_congr_ae
    filter_upwards [hF.ae_eq_mk] with y hy
    rw [hy]
  have ha : Measurable a := Real.continuous_sqrt.measurable.inv
  have hUm (b : Vec n) : AEStronglyMeasurable (U b) μ := by
    refine htimeMeas b (fun z => G 1 z (e i)) ((hGcont 1).clm_apply continuous_const)
      (fun t => a t ^ n * a t) ((ha.pow_const n).mul ha) (U b) fun t _ => ?_
    simp only [U, hGscale t, smul_apply, smul_eq_mul]
  have hHm (b : Vec n) (j : Fin n) : AEStronglyMeasurable (fun t => H b t j) μ := by
    refine htimeMeas b (fun z => J 1 z (e j)) ((hJcont 1).clm_apply continuous_const)
      (fun t => a t ^ n * t⁻¹) ((ha.pow_const n).mul measurable_id.inv)
      (fun t => H b t j) fun t ht => ?_
    simp only [H, J, G, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      fderiv_fderiv_heatKernel_eq_scaled_unit ht, a]
  have hrpow : Integrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) μ := by
    have heq : (∫ t in Ioc (0 : ℝ) 1, t ^ (-(1 / 2 : ℝ))) = 2 := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
      have he : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [he, Real.one_rpow, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      norm_num
    by_contra h
    change (∫ t : ℝ, t ^ (-(1 / 2 : ℝ)) ∂μ) = 2 at heq
    rw [integral_undef h] at heq
    norm_num at heq
  have hUi (b : Vec n) : Integrable (U b) μ :=
    (hrpow.const_mul ((B : ℝ) * (∫ z : Vec n, ‖G 1 z‖))).mono' (hUm b)
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht =>
        (hUspace b t ht.1).2))

  let lift (j : Fin n) := ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec m) (innerSL ℝ (e j))
  have hlift (j : Fin n) (w : Vec m) (v : Vec n) :
      lift j w v = e.toBasis.repr v j • w := by
    change ⟪e j, v⟫ • w = e.repr v j • w
    rw [e.repr_apply_apply]
  have hlift_le (j : Fin n) (w : Vec m) : ‖lift j w‖ ≤ ‖w‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [hlift, norm_smul, mul_comm ‖w‖]
    exact mul_le_mul_of_nonneg_right (hcoord v j) (norm_nonneg _)
  let T (b : Vec n) (t : ℝ) : Vec n →L[ℝ] Vec m := ∑ j : Fin n, lift j (H b t j)
  have hTm (b : Vec n) : AEStronglyMeasurable (T b) μ :=
    Finset.univ.aestronglyMeasurable_fun_sum fun j _ =>
      (lift j).continuous.comp_aestronglyMeasurable (hHm b j)
  have hTcoeff (b : Vec n) (t : ℝ) (j : Fin n) : T b t (e j) = H b t j := by
    have hj : e.toBasis.repr (e j) = Finsupp.single j 1 := e.toBasis.repr_self j
    simp [T, ContinuousLinearMap.sum_apply, hlift, hj, Finsupp.single_apply]

  have hfixed (t : ℝ) (ht : 0 < t) (b : Vec n) :
      HasFDerivAt (fun v => U v t) (T b t) b := by
    obtain ⟨L, hL, hval⟩ := separatedPotential_fixedSpace hF hcompact hB
      (fun z => G t z (e i)) (J t)
      ((hGcont t).clm_apply continuous_const) (hJcont t)
      (fun z => (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp z
        (((hGdiff t).differentiable one_ne_zero z).hasFDerivAt))
      b (hUspace b t ht).1
    have heq : L = T b t := by
      apply ContinuousLinearMap.coe_injective
      apply e.toBasis.ext
      intro j
      exact (hval (e j)).trans (hTcoeff b t j).symm
    exact heq ▸ hL
  let M (j : Fin n) : ℝ := (B : ℝ) / δ ^ 2 *
    (∫ z : Vec n, ‖J 1 z (e j)‖ * ‖z‖ ^ 2)
  have hsize (b : Vec n) (hb : b ∈ Metric.ball c r) (t : ℝ) (ht : 0 < t) (j : Fin n) :
      ‖H b t j‖ ≤ M j :=
    (integrable_and_norm_heatHessian_separatedFlux_fixedTime ht b (e j) (e i) hδ
      hF hB (hsep b hb)).2
  have hconst (d : ℝ) : Integrable (fun _ : ℝ => d) μ :=
    ((continuous_const : Continuous (fun _ : ℝ => d)).intervalIntegrable 0 1).1
  have hTi : ∀ᵐ t ∂μ, ∀ v ∈ Metric.ball c r, ‖T v t‖ ≤ ∑ j : Fin n, M j := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht v hv => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      (hlift_le j (H v t j)).trans (hsize v hv t ht.1 j))
  change ∀ x ∈ Metric.ball c r, ∃ L : Vec n →L[ℝ] Vec m,
    HasFDerivAt (fun b => ∫ t, U b t ∂μ) L x ∧
      ∀ j : Fin n, L (e j) = ∫ t, H x t j ∂μ
  intro x hx
  have hd : ∀ᵐ t ∂μ, ∀ v ∈ Metric.ball c r,
      HasFDerivAt (fun b => U b t) (T v t) v :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht v _ => hfixed t ht.1 v)
  obtain ⟨hTx, hderiv⟩ := separatedPotential_parametric_integral
    (Metric.isOpen_ball.mem_nhds hx) (Eventually.of_forall hUm) (hUi x)
    (hTm x) hTi (hconst _) hd
  refine ⟨∫ t, T x t ∂μ, hderiv, ?_⟩
  intro j
  rw [ContinuousLinearMap.integral_apply hTx (e j)]
  exact integral_congr_ae (ae_of_all _ fun t => hTcoeff x t j)

end Schauder
