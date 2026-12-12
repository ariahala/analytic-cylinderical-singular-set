import Schauder.PDE.Heat.Representation.HeatConvolutionContinuousPointTrace
import Schauder.PDE.Heat.Convolution.HeatSourceConvolutionBound
import Schauder.PDE.Heat.Kernel.HeatKernel
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod

namespace Schauder

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

private theorem traceKernel_mass_pos (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ z : Vec n, heatKernel t z ∂volume) = 1 ∧
      ∀ z : Vec n, 0 < heatKernel t z := by
  by_cases hn : n = 0
  · subst n
    have hz (z : Vec 0) : z = 0 := by
      ext i
      exact Fin.elim0 i
    have huniv : (univ : Set (Vec 0)) = {0} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨mem_univ _, fun z _ => hz z⟩
    have hc : IsCompact (univ : Set (Vec 0)) := huniv.symm ▸ isCompact_singleton
    letI : IsFiniteMeasure (volume : Measure (Vec 0)) := ⟨hc.measure_lt_top⟩
    have hG (z : Vec 0) : heatGaussian z = 1 := by
      rw [hz z]
      simp [heatGaussian]
    have hGi : Integrable (heatGaussian (N := 0)) volume :=
      (integrable_const (1 : ℝ)).congr (Eventually.of_forall fun z => (hG z).symm)
    have hGp (z : Vec 0) : 0 < heatGaussian z := by
      rw [hG]
      exact zero_lt_one
    have hs : Function.support (heatGaussian (N := 0)) = univ :=
      Set.eq_univ_of_forall fun z => (hGp z).ne'
    have hI : 0 < ∫ z : Vec 0, heatGaussian z ∂volume := by
      rw [integral_pos_iff_support_of_nonneg (fun z => (hGp z).le) hGi, hs]
      exact isOpen_univ.measure_pos volume Set.univ_nonempty
    have hk (z : Vec 0) :
        heatKernel t z = (∫ q : Vec 0, heatGaussian q ∂volume)⁻¹ * heatGaussian z := by
      simp only [heatKernel, pow_zero, one_mul, hG]
    refine ⟨?_, fun z => ?_⟩
    · simp_rw [hk]
      rw [integral_const_mul]
      exact inv_mul_cancel₀ hI.ne'
    · rw [hk]
      exact mul_pos (inv_pos.mpr hI) (hGp z)
  · letI : NeZero n := ⟨hn⟩
    exact ⟨heatKernel_integral_one ht, heatKernel_pos ht⟩

private theorem traceKernel_symm {n : ℕ} (t : ℝ) (x y : Vec n) :
    heatKernel t (x - y) = heatKernel t (y - x) := by
  rw [← neg_sub y x]
  simp only [heatKernel, smul_neg, heatGaussian, norm_neg]

private theorem traceKernel_continuous {n : ℕ} (t : ℝ) :
    Continuous (heatKernel (N := n) t) := by
  unfold heatKernel heatGaussian
  fun_prop

private theorem traceKernel_translate {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Vec n) :
    Integrable (fun y : Vec n => heatKernel t (x - y)) volume ∧
      (∫ y : Vec n, heatKernel t (x - y) ∂volume) = 1 := by
  have hm : (∫ y : Vec n, heatKernel t (x - y) ∂volume) = 1 :=
    (integral_sub_left_eq_self (heatKernel (N := n) t) (volume : Measure (Vec n)) x).trans
      (traceKernel_mass_pos n ht).1
  refine ⟨?_, hm⟩
  by_contra hi
  rw [integral_undef hi] at hm
  exact zero_ne_one hm

private theorem traceConvolution_measurable {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : Vec n → E} (hf : Measurable f) (t : ℝ) :
    Measurable (fun x : Vec n => ∫ y : Vec n, heatKernel t (x - y) • f y ∂volume) := by
  have hk : Measurable (fun p : Vec n × Vec n => heatKernel t (p.1 - p.2)) :=
    (traceKernel_continuous t).measurable.comp (measurable_fst.sub measurable_snd)
  exact (hk.smul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable

private theorem traceConvolution_scalar_limit {n : ℕ} {φ : Vec n → ℝ}
    (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) (y : Vec n) :
    Tendsto (fun t : ℝ => ∫ x : Vec n, heatKernel t (y - x) * φ x ∂volume)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (φ y)) := by
  let e : Vec 1 := EuclideanSpace.single (0 : Fin 1) 1
  have he : ‖e‖ = 1 := by simp [e]
  let J : ℝ →L[ℝ] Vec 1 := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  let R : Vec 1 →L[ℝ] ℝ := innerSL ℝ e
  have hRe : R e = 1 := by
    change inner ℝ e e = 1
    simpa only [he, one_pow] using real_inner_self_eq_norm_sq e
  have hRJ (a : ℝ) : R (J a) = a := by
    change R (a • e) = a
    rw [map_smul, hRe, smul_eq_mul, mul_one]
  have hf : Continuous (fun x => φ x • e) := hφ.smul continuous_const
  have hlim := tendsto_heatKernel_convolution_at_continuous_point hf.measurable y
    (fun x => by simpa only [norm_smul, he, mul_one] using hC x) hf.continuousAt
  have hlimR := (R.continuous.continuousAt (x := J (φ y))).tendsto.comp hlim
  have hcongr : ∀ᶠ t : ℝ in 𝓝[Ioi (0 : ℝ)] 0,
      R (∫ x : Vec n, heatKernel t (y - x) • (φ x • e) ∂volume) =
        ∫ x : Vec n, heatKernel t (y - x) * φ x ∂volume := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with t ht
    have hk := traceKernel_translate ht y
    have hi : Integrable (fun x : Vec n => heatKernel t (y - x) * φ x) volume := by
      refine (hk.1.const_mul C).mono'
        (((traceKernel_continuous t).comp (continuous_const.sub continuous_id)).mul
          hφ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      have hp := ((traceKernel_mass_pos n ht).2 (y - x)).le
      rw [norm_mul, Real.norm_eq_abs (heatKernel t (y - x)), abs_of_nonneg hp,
        mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC x) hp
    have hmap :
        (∫ x : Vec n, heatKernel t (y - x) • (φ x • e) ∂volume) =
          J (∫ x : Vec n, heatKernel t (y - x) * φ x ∂volume) := by
      simp_rw [smul_smul]
      change (∫ x : Vec n, J (heatKernel t (y - x) * φ x) ∂volume) = _
      first
      | exact J.integral_comp_comm hi
      | exact (J.integral_comp_comm hi).symm
    rw [hmap, hRJ]
  change Tendsto
    (fun t : ℝ => R (∫ x : Vec n, heatKernel t (y - x) • (φ x • e) ∂volume))
    (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (R (J (φ y)))) at hlimR
  rw [hRJ] at hlimR
  exact (tendsto_congr' hcongr).mp hlimR

private theorem traceMajorant_integrable {n m : ℕ} {W : Vec n → Vec m}
    (hW : Measurable W) (hWi : Integrable W volume) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) :
    Integrable (fun p : Vec n × Vec n => (C * ‖W p.1‖) * heatKernel t (p.1 - p.2))
      ((volume : Measure (Vec n)).prod (volume : Measure (Vec n))) := by
  have hm : Measurable (fun p : Vec n × Vec n => (C * ‖W p.1‖) * heatKernel t (p.1 - p.2)) :=
    (measurable_const.mul (hW.norm.comp measurable_fst)).mul
      ((traceKernel_continuous t).measurable.comp (measurable_fst.sub measurable_snd))
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  constructor
  · apply ae_of_all
    intro y
    exact (traceKernel_translate (n := n) ht y).1.const_mul (C * ‖W y‖)
  · have hmass (y : Vec n) :
        (∫ x : Vec n, ‖(C * ‖W y‖) * heatKernel t (y - x)‖) = C * ‖W y‖ := by
      have hp (x : Vec n) : 0 ≤ (C * ‖W y‖) * heatKernel t (y - x) :=
        mul_nonneg (mul_nonneg hC (norm_nonneg _)) ((traceKernel_mass_pos n ht).2 _).le
      simp only [Real.norm_of_nonneg (hp _), integral_const_mul, (traceKernel_translate ht y).2, mul_one]
    change Integrable (fun y : Vec n => ∫ x : Vec n, ‖(C * ‖W y‖) * heatKernel t (y - x)‖) volume
    simp_rw [hmass]
    exact hWi.norm.const_mul C

private theorem traceConvolution_test_swap {n m : ℕ} {W : Vec n → Vec m}
    (hW : Measurable W) (hWi : Integrable W volume)
    {φ : Vec n → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C)
    {t : ℝ} (ht : 0 < t) :
    (∫ x : Vec n, φ x • (∫ y : Vec n, heatKernel t (x - y) • W y)) =
      ∫ y : Vec n, (∫ x : Vec n, heatKernel t (y - x) * φ x) • W y := by
  let F (y x : Vec n) : Vec m := φ x • (heatKernel t (x - y) • W y)
  let K (y x : Vec n) := (C * ‖W y‖) * heatKernel t (y - x)
  have hFm : Measurable (Function.uncurry F) :=
    (hφ.measurable.comp measurable_snd).smul
      (((traceKernel_continuous t).measurable.comp
        (measurable_snd.sub measurable_fst)).smul (hW.comp measurable_fst))
  have hKp : Integrable (Function.uncurry K)
      ((volume : Measure (Vec n)).prod (volume : Measure (Vec n))) :=
    traceMajorant_integrable hW hWi ((norm_nonneg (φ 0)).trans (hC 0)) ht
  have hKn (y x : Vec n) : ‖F y x‖ ≤ K y x := by
    have hp := ((traceKernel_mass_pos n ht).2 (y - x)).le
    change ‖φ x • (heatKernel t (x - y) • W y)‖ ≤ _
    rw [traceKernel_symm t x y, norm_smul, norm_smul,
      Real.norm_eq_abs (heatKernel t (y - x)), abs_of_nonneg hp]
    calc
      ‖φ x‖ * (heatKernel t (y - x) * ‖W y‖) ≤
          C * (heatKernel t (y - x) * ‖W y‖) :=
        mul_le_mul_of_nonneg_right (hC x) (mul_nonneg hp (norm_nonneg _))
      _ = K y x := by dsimp [K]; ring
  have hFp : Integrable (Function.uncurry F)
      ((volume : Measure (Vec n)).prod (volume : Measure (Vec n))) :=
    hKp.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun p => hKn p.1 p.2)
  calc
    (∫ x : Vec n, φ x • (∫ y : Vec n, heatKernel t (x - y) • W y) ∂volume) =
        ∫ x : Vec n, ∫ y : Vec n, F y x ∂volume ∂volume := by
      simp only [F, integral_smul]
    _ = ∫ y : Vec n, ∫ x : Vec n, F y x ∂volume ∂volume :=
      (integral_integral_swap hFp).symm
    _ = ∫ y : Vec n, (∫ x : Vec n, heatKernel t (y - x) * φ x) • W y ∂volume := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      have heq (x : Vec n) : F y x = (heatKernel t (y - x) * φ x) • W y := by
        dsimp [F]
        rw [smul_smul, traceKernel_symm t x y, mul_comm (φ x)]
      simp_rw [heq]
      rw [integral_smul_const]

private theorem traceConvolution_test_limit {n m : ℕ} {W v : Vec n → Vec m}
    (hW : Measurable W) (hWi : Integrable W volume) (B : ℝ≥0)
    (τ : ℕ → ℝ) (hτpos : ∀ j, 0 < τ j) (hτ : Tendsto τ atTop (𝓝[Ioi (0 : ℝ)] 0))
    (hHlim : ∀ x, Tendsto (fun j => ∫ y : Vec n, heatKernel (τ j) (x-y) • W y) atTop (𝓝 (v x)))
    (hHbound : ∀ {t : ℝ}, 0 < t → ∀ x : Vec n, ‖∫ y : Vec n, heatKernel t (x-y) • W y‖ ≤ (B : ℝ))
    (φ : Vec n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x : Vec n, φ x • v x) = ∫ y : Vec n, φ y • W y := by
  let H (t : ℝ) (x : Vec n) := ∫ y : Vec n, heatKernel t (x - y) • W y
  have hHmeas (t : ℝ) : Measurable (H t) := traceConvolution_measurable hW t
  have hφi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hbdd : BddAbove (range fun x => ‖φ x‖) :=
    hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hφc.norm
  let C : ℝ := sSup (range fun x => ‖φ x‖)
  have hC (x : Vec n) : ‖φ x‖ ≤ C := le_csSup hbdd ⟨x, rfl⟩
  let P (t : ℝ) (y : Vec n) := ∫ x : Vec n, heatKernel t (y - x) * φ x ∂volume
  have hPm (t : ℝ) : Measurable (P t) := by
    simpa only [P, smul_eq_mul] using traceConvolution_measurable hφ.continuous.measurable t
  have hPbound {t : ℝ} (ht : 0 < t) (y : Vec n) : ‖P t y‖ ≤ C := by
    have hk := traceKernel_translate ht y
    calc
      ‖P t y‖ ≤ ∫ x : Vec n, C * heatKernel t (y - x) ∂volume :=
        norm_integral_le_of_norm_le (hk.1.const_mul C)
          (Eventually.of_forall fun x => by
            have hp := ((traceKernel_mass_pos n ht).2 (y - x)).le
            rw [norm_mul, Real.norm_eq_abs (heatKernel t (y - x)), abs_of_nonneg hp,
              mul_comm C]
            exact mul_le_mul_of_nonneg_left (hC x) hp)
      _ = C := by rw [integral_const_mul, hk.2, mul_one]
  have hswap {t : ℝ} (ht : 0 < t) :
      (∫ x : Vec n, φ x • H t x) = ∫ y : Vec n, P t y • W y :=
    traceConvolution_test_swap hW hWi hφ.continuous hC ht
  have hL : Tendsto (fun j => ∫ x : Vec n, φ x • H (τ j) x ∂volume) atTop
      (𝓝 (∫ x : Vec n, φ x • v x ∂volume)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (B : ℝ) * ‖φ x‖)
    · exact fun j => (hφ.continuous.measurable.smul (hHmeas (τ j))).aestronglyMeasurable
    · exact hφi.norm.const_mul _
    · intro j
      refine Eventually.of_forall fun x => ?_
      rw [norm_smul, mul_comm (B : ℝ)]
      exact mul_le_mul_of_nonneg_left (hHbound (hτpos j) x) (norm_nonneg _)
    · exact Eventually.of_forall fun x => tendsto_const_nhds.smul (hHlim x)
  have hR : Tendsto (fun j => ∫ y : Vec n, P (τ j) y • W y ∂volume) atTop
      (𝓝 (∫ y : Vec n, φ y • W y ∂volume)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => C * ‖W y‖)
    · exact fun j => ((hPm (τ j)).smul hW).aestronglyMeasurable
    · exact hWi.norm.const_mul _
    · intro j
      refine Eventually.of_forall fun y => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hPbound (hτpos j) y) (norm_nonneg _)
    · exact Eventually.of_forall fun y =>
        ((traceConvolution_scalar_limit hφ.continuous hC y).comp hτ).smul tendsto_const_nhds
  exact tendsto_nhds_unique hL
    ((tendsto_congr' (Eventually.of_forall fun j => hswap (hτpos j))).mpr hR)

/-- A pointwise positive-time heat trace of essentially bounded integrable data agrees
with the data almost everywhere, without specifying its values on a null set. -/
theorem ae_eq_of_tendsto_heatConvolution {n m : ℕ} {w v : Vec n → Vec m}
    (hw : Integrable w volume) {B : ℝ≥0}
    (hB : ∀ᵐ y ∂(volume : Measure (Vec n)), ‖w y‖ ≤ (B : ℝ))
    (htrace : ∀ x : Vec n,
      Tendsto (fun t : ℝ => ∫ y : Vec n, heatKernel t (x - y) • w y ∂volume)
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (v x))) :
    v =ᵐ[(volume : Measure (Vec n))] w := by
  -- Use an everywhere bounded measurable version only inside the proof.
  let g : Vec n → Vec m := hw.aestronglyMeasurable.mk w
  have hg : Measurable g := hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let W : Vec n → Vec m := fun y => if ‖g y‖ ≤ (B : ℝ) then g y else 0
  have hW : Measurable W :=
    Measurable.ite (measurableSet_le hg.norm measurable_const) hg measurable_const
  have hWw : W =ᵐ[(volume : Measure (Vec n))] w := by
    filter_upwards [hw.aestronglyMeasurable.ae_eq_mk, hB] with y hy hb
    have hgy : w y = g y := hy
    simpa only [W, ← hgy, if_pos hb]
  have hWi : Integrable W volume := hw.congr hWw.symm
  have hWB (y : Vec n) : ‖W y‖ ≤ (B : ℝ) := by
    by_cases hy : ‖g y‖ ≤ (B : ℝ)
    · simpa only [W, if_pos hy] using hy
    · simpa only [W, if_neg hy, norm_zero] using B.coe_nonneg
  let H (t : ℝ) (x : Vec n) := ∫ y : Vec n, heatKernel t (x - y) • W y ∂volume
  have hHtrace (x : Vec n) :
      Tendsto (fun t => H t x) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (v x)) := by
    have heq (t : ℝ) :
        (∫ y : Vec n, heatKernel t (x - y) • w y ∂volume) = H t x := by
      apply integral_congr_ae
      filter_upwards [hWw] with y hy
      rw [hy]
    exact (tendsto_congr' (Eventually.of_forall heq)).mp (htrace x)
  have hHmeas (t : ℝ) : Measurable (H t) := traceConvolution_measurable hW t
  have hHbound {t : ℝ} (ht : 0 < t) (x : Vec n) : ‖H t x‖ ≤ (B : ℝ) := by
    have heq : H t x = ∫ z : Vec n, heatKernel t z • W (x - z) ∂volume := by
      simpa only [H, sub_sub_cancel] using
        (integral_sub_left_eq_self (fun z : Vec n => heatKernel t z • W (x - z))
          (volume : Measure (Vec n)) x)
    rw [heq]
    exact norm_heatKernel_source_convolution_le_sup hWB ht x
  let τ (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have hτpos (j : ℕ) : 0 < τ j := by
    dsimp [τ]
    positivity
  have hdenom : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop k] with j hj
    exact (hk.trans (Nat.cast_le.mpr hj)).trans (le_add_of_nonneg_right zero_le_one)
  have hτ : Tendsto τ atTop (𝓝[Ioi (0 : ℝ)] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp hdenom, Eventually.of_forall hτpos⟩
  have hHlim (x : Vec n) : Tendsto (fun j => H (τ j) x) atTop (𝓝 (v x)) :=
    (hHtrace x).comp hτ
  have hv : Measurable v := by
    first
    | exact measurable_of_tendsto_metrizable (fun j => hHmeas (τ j))
        (tendsto_pi_nhds.mpr hHlim)
    | exact measurable_of_tendsto_metrizable' (fun j => hHmeas (τ j)) hHlim
  have hvB (x : Vec n) : ‖v x‖ ≤ (B : ℝ) :=
    le_of_tendsto (hHlim x).norm (Eventually.of_forall fun j => hHbound (hτpos j) x)
  have hvl : LocallyIntegrable v volume := by
    intro x
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
    letI : IsFiniteMeasure (volume.restrict (Metric.closedBall x 1)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (isCompact_closedBall x 1).measure_lt_top⟩
    exact (integrable_const (B : ℝ)).mono' hv.aestronglyMeasurable
      (Eventually.of_forall hvB)
  have hvW : v =ᵐ[volume] W := ae_eq_of_integral_contDiff_smul_eq hvl hWi.locallyIntegrable
    (traceConvolution_test_limit hW hWi B τ hτpos hτ hHlim hHbound)
  exact hvW.trans hWw

end Schauder
