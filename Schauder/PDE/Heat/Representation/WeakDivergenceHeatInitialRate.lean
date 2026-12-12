import Schauder.PDE.Heat.Representation.WeakDivergenceHeatDifferentiation
import Schauder.PDE.Heat.Divergence.HeatDivergenceBoundedFlux
import Schauder.PDE.Heat.Representation.HeatConvolutionContinuousPointTrace
import Mathlib.Analysis.Calculus.MeanValue

namespace Schauder

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology

private theorem tendsto_heatConvolution_sq_at_integrable_continuous_point
    {N m : ℕ} {u : Vec N → Vec m} (hu : Integrable u) (x : Vec N)
    (hux : ContinuousAt u x) :
    Tendsto (fun s : ℝ => ∫ y, heatKernel (s ^ 2) (x - y) • u y)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (u x)) := by
  classical
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hux 1 zero_lt_one
  -- Use a bounded measurable representative on the ball and zero outside.
  let w := hu.aestronglyMeasurable.mk u
  let S := toMeasurable (volume : Measure (Vec N)) {y | u y ≠ w y}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS₀ : (volume : Measure (Vec N)) S = 0 := by
    dsimp only [S]
    rw [measure_toMeasurable]
    exact ae_iff.mp hu.aestronglyMeasurable.ae_eq_mk
  have hw (y : Vec N) (hy : y ∉ S) : w y = u y := by
    by_contra h
    exact hy (subset_toMeasurable _ _ (Ne.symm h))
  let v := (ball x δ).piecewise (S.piecewise (fun _ => u x) w) (fun _ => 0)
  have hv : Measurable v :=
    Measurable.piecewise measurableSet_ball
      (Measurable.piecewise hS measurable_const
        hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
      measurable_const
  have hvlocal (y : Vec N) (hy : y ∈ ball x δ) : v y = u x ∨ v y = u y := by
    by_cases h : y ∈ S
    · left
      simp only [v, Set.piecewise, if_pos hy, if_pos h]
    · right
      simpa only [v, Set.piecewise, if_pos hy, if_neg h] using hw y h
  have hvx : v x = u x := (hvlocal x (mem_ball_self hδ)).elim id id
  have hvcont : ContinuousAt v x := by
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨r, hr, hru⟩ := Metric.continuousAt_iff.mp hux ε hε
    refine ⟨min r δ, lt_min hr hδ, ?_⟩
    intro y hy
    rw [hvx]
    rcases hvlocal y (lt_of_lt_of_le hy (min_le_right _ _)) with h | h
    · simpa only [h, dist_self] using hε
    · rw [h]
      exact hru (lt_of_lt_of_le hy (min_le_left _ _))
  have hvbound (y : Vec N) : ‖v y‖ ≤ ‖u x‖ + 1 := by
    by_cases hy : y ∈ ball x δ
    · rcases hvlocal y hy with h | h
      · rw [h]
        linarith
      · rw [h]
        calc
          ‖u y‖ ≤ ‖u y - u x‖ + ‖u x‖ := norm_le_norm_sub_add _ _
          _ ≤ ‖u x‖ + 1 := by
            have hh : ‖u y - u x‖ < 1 := by
              simpa only [dist_eq_norm] using hnear (show dist y x < δ from hy)
            linarith only [hh]
    · simp only [v, Set.piecewise, if_neg hy, norm_zero]
      positivity
  have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝[Set.Ioi (0 : ℝ)] 0) := by
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
    · have hcont : Continuous (fun s : ℝ => s ^ 2) := continuous_id.pow 2
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with s hs
      change 0 < s ^ 2
      exact pow_pos (show 0 < s from hs) 2
  have hvtrace := (tendsto_heatKernel_convolution_at_continuous_point hv x hvbound hvcont).comp hsq
  rw [hvx] at hvtrace
  have hae : ∀ᵐ y ∂(volume : Measure (Vec N)), y ∉ S := ae_iff.mpr (by simpa using hS₀)
  let a : ℝ := δ ^ 2 / (4 * ((N + 1 : ℕ) : ℝ))
  let c : ℝ := |∫ z : Vec N, heatGaussian z|⁻¹
  have ha : 0 < a := by dsimp only [a]; positivity
  have hc : 0 ≤ c := inv_nonneg.mpr (abs_nonneg _)
  -- Away from the ball, the exponential absorbs the full scaling prefactor.
  have hprofile (s : ℝ) (hs : 0 < s) (z : Vec N) :
      ‖heatKernel (s ^ 2) z‖ =
        c * (s ^ N)⁻¹ * Real.exp (-(‖z‖ ^ 2) / (4 * s ^ 2)) := by
    rw [heatKernel, heatGaussian_inv_sqrt_smul (pow_pos hs 2), Real.sqrt_sq hs.le,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_mul, abs_pow, abs_of_nonneg hs.le,
      abs_of_nonneg (Real.exp_nonneg _), mul_inv_rev]
  have htail (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (z : Vec N) (hz : δ ≤ ‖z‖) :
      ‖heatKernel (s ^ 2) z‖ ≤ (c / a ^ (N + 1)) * s := by
    have hbase : Real.exp (-(a / s)) ≤ s / a := by
      have hle : a / s ≤ Real.exp (a / s) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (a / s))
      rw [Real.exp_neg]
      simpa only [inv_div] using (inv_anti₀ (div_pos ha hs) hle)
    have hscale : ((N + 1 : ℕ) : ℝ) * (a / s) = δ ^ 2 / (4 * s) := by
      dsimp only [a]
      field_simp
      <;> ring
    have hsqle : s ^ 2 ≤ s := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs₁)]
    have harg : δ ^ 2 / (4 * s) ≤ ‖z‖ ^ 2 / (4 * s ^ 2) :=
      (div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ.le hz 2) (by positivity))
    calc
      ‖heatKernel (s ^ 2) z‖ ≤ c * (s ^ N)⁻¹ * (s / a) ^ (N + 1) := by
        rw [hprofile s hs z]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          Real.exp (-(‖z‖ ^ 2) / (4 * s ^ 2)) ≤
              Real.exp (((N + 1 : ℕ) : ℝ) * (-(a / s))) :=
            Real.exp_le_exp.mpr (by
              rw [mul_neg, hscale]
              calc
                -(‖z‖ ^ 2) / (4 * s ^ 2) = -(‖z‖ ^ 2 / (4 * s ^ 2)) := by ring
                _ ≤ -(δ ^ 2 / (4 * s)) := neg_le_neg harg)
          _ = (Real.exp (-(a / s))) ^ (N + 1) := Real.exp_nat_mul _ _
          _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hbase _
      _ = _ := by
        rw [div_pow, pow_succ s N]
        field_simp [hs.ne', ha.ne', pow_ne_zero N hs.ne']
        <;> ring
  have herr (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) :
      ‖(∫ y, heatKernel (s ^ 2) (x - y) • u y) -
        (∫ y, heatKernel (s ^ 2) (x - y) • v y)‖ ≤
        ((c / a ^ (N + 1)) * s) * ∫ y, ‖u y‖ := by
    let k (y : Vec N) := heatKernel (s ^ 2) (x - y)
    have hk : Continuous k := by
      change Continuous (fun y : Vec N => heatKernel (s ^ 2) (x - y))
      simp only [heatKernel, heatGaussian_inv_sqrt_smul (pow_pos hs 2)]
      fun_prop
    have hkbound (y : Vec N) : ‖k y‖ ≤ c * (s ^ N)⁻¹ := by
      rw [show ‖k y‖ = _ from hprofile s hs (x - y)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hdom := hu.norm.const_mul (c * (s ^ N)⁻¹)
    have hui : Integrable (fun y => k y • u y) :=
      hdom.mono' (hk.aestronglyMeasurable.smul hu.aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hkbound y) (norm_nonneg _))
    have hvi : Integrable (fun y => k y • v y) := by
      refine hdom.mono' (hk.aestronglyMeasurable.smul hv.aestronglyMeasurable) ?_
      filter_upwards [hae] with y hy
      by_cases hyδ : y ∈ ball x δ
      · simpa only [v, Set.piecewise, if_pos hyδ, if_neg hy, hw y hy, norm_smul] using
          mul_le_mul_of_nonneg_right (hkbound y) (norm_nonneg (u y))
      · simp only [v, Set.piecewise, if_neg hyδ, smul_zero, norm_zero]
        positivity
    change ‖(∫ y, k y • u y) - (∫ y, k y • v y)‖ ≤ _
    rw [← integral_sub hui hvi, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hui.sub hvi).norm (hu.norm.const_mul _) ?_)
    filter_upwards [hae] with y hy
    by_cases hyδ : y ∈ ball x δ
    · simp only [v, Set.piecewise, if_pos hyδ, if_neg hy, hw y hy, sub_self, norm_zero]
      positivity
    · have hz : δ ≤ ‖x - y‖ := by
        simpa only [mem_ball, not_lt, dist_comm y x, dist_eq_norm] using hyδ
      simp only [v, Set.piecewise, if_neg hyδ, smul_zero, sub_zero, norm_smul]
      exact mul_le_mul_of_nonneg_right (htail s hs hs₁ (x - y) hz) (norm_nonneg _)
  have herror : Tendsto (fun s : ℝ =>
      (∫ y, heatKernel (s ^ 2) (x - y) • u y) -
        (∫ y, heatKernel (s ^ 2) (x - y) • v y))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero' (g := fun s : ℝ => ((c / a ^ (N + 1)) * s) * ∫ y, ‖u y‖)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))]
        with s hs hs₁
      exact herr s hs (le_of_lt hs₁)
    · have hcont : Continuous (fun s : ℝ => ((c / a ^ (N + 1)) * s) * ∫ y, ‖u y‖) :=
        (continuous_const.mul continuous_id).mul continuous_const
      simpa only [mul_zero, zero_mul] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using herror.add hvtrace

/-- For a compactly supported weak solution of `Δu = div A`, the error at a
continuous point is bounded by `2 * K_N * M * √t`, where `M` bounds the sum of
the componentwise flux bounds and `K_N` is the unit-time gradient moment. -/
theorem norm_heatConvolution_sub_value_le_sqrt_of_weakDivergence
    {N m : ℕ} {u : Vec N → Vec m} {A : Fin N → Vec N → Vec m}
    (hu : Integrable u) (hcu : HasCompactSupport u)
    (hAi : ∀ i, Integrable (A i)) (hcA : ∀ i, HasCompactSupport (A i))
    (hweak : ∀ φ : Vec N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
      (∫ y, (∑ i : Fin N, fderiv ℝ
        (fun z : Vec N => fderiv ℝ φ z (e i)) y (e i)) • u y) =
        -(∑ i : Fin N, (∫ y, fderiv ℝ φ y (e i) • A i y)))
    (hA : ∀ i, Continuous (A i)) (B : Fin N → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hAB : ∀ i y, ‖A i y‖ ≤ B i) {M : ℝ} (_hM : 0 ≤ M)
    (hBM : (∑ i : Fin N, B i) ≤ M)
    (x : Vec N) (hux : ContinuousAt u x) {t : ℝ} (ht : 0 < t) :
    ‖(∫ y, heatKernel t (x - y) • u y) - u x‖ ≤
      2 * (∫ y : Vec N, ‖fderiv ℝ (heatKernel 1) y‖) * M * Real.sqrt t := by
  classical
  let K : ℝ := ∫ y : Vec N, ‖fderiv ℝ (heatKernel 1) y‖
  have hK : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
  have he (i : Fin N) : ‖e i‖ ≤ 1 := (e.orthonormal.norm_eq_one i).le
  let Q (r : ℝ) (i : Fin N) (y : Vec N) :=
    fderiv ℝ (heatKernel r) y (e i) • A i (x - y)
  let D (r : ℝ) : Vec m :=
    ∑ i : Fin N, (∫ y, fderiv ℝ (heatKernel r) (x - y) (e i) • A i y)
  have hD (r : ℝ) (hr : 0 < r) : ‖D r‖ ≤ (Real.sqrt r)⁻¹ * K * M := by
    have hi (i : Fin N) : Integrable (Q r i) := by
      let A' (j : Fin N) : Vec N → Vec m := if j = i then A j else 0
      have hc' (j : Fin N) : Continuous (A' j) := by
        change Continuous (if j = i then A j else 0)
        by_cases h : j = i
        · rw [if_pos h]
          exact hA j
        · rw [if_neg h]
          exact continuous_const
      have hb' (j : Fin N) (y : Vec N) : ‖A' j y‖ ≤ B j := by
        by_cases h : j = i <;> simp [A', h, hAB, hB]
      have hs (y : Vec N) :
          (∑ j : Fin N, fderiv ℝ (heatKernel r) y (e j) • A' j (x - y)) = Q r i y := by
        rw [Finset.sum_eq_single i]
        · simp only [A', if_pos rfl, Q]
        · intro j _ hj
          simp only [A', if_neg hj, Pi.zero_apply, smul_zero]
        · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
      simpa only [hs] using
        (norm_heatKernel_divergence_convolution_le_bounded_flux hr x e he A' hc' B hB hb').1
    have hcenter : D r = ∫ y, ∑ i : Fin N, Q r i y := by
      calc
        D r = ∑ i : Fin N, ∫ y, Q r i y := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simpa only [Q, sub_sub_cancel] using
            (integral_sub_left_eq_self (Q r i) (volume : Measure (Vec N)) x)
        _ = _ := (integral_finsetSum _ fun i _ => hi i).symm
    rw [hcenter]
    exact (norm_heatKernel_divergence_convolution_le_bounded_flux hr x e he A hA B hB hAB).2.trans
      (mul_le_mul_of_nonneg_left hBM (mul_nonneg
        (inv_nonneg.mpr (Real.sqrt_nonneg r)) hK))
  let H (s : ℝ) : Vec m := ∫ y, heatKernel (s ^ 2) (x - y) • u y
  have hderiv (s : ℝ) (hs : 0 < s) :
      HasDerivAt H ((2 * s) • D (s ^ 2)) s := by
    have hw : ∀ φ : Vec N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ y, (∑ i : Fin N, fderiv ℝ
          (fun z : Vec N => fderiv ℝ φ z (e i)) y (e i)) • u y) =
          (∫ y : Vec N, φ y • (0 : Vec m)) -
            ∑ i : Fin N, (∫ y, fderiv ℝ φ y (e i) • A i y) := by
      intro φ hφ hcφ
      simpa only [smul_zero, integral_zero, zero_sub] using hweak φ hφ hcφ
    have hc₀ : HasCompactSupport (0 : Vec N → Vec m) := by
      change IsCompact (closure (Function.support (0 : Vec N → Vec m)))
      simp
    have hd : HasDerivAt (fun r : ℝ => ∫ y, heatKernel r (x - y) • u y)
        (D (s ^ 2)) (s ^ 2) := by
      simpa only [Pi.zero_apply, smul_zero, integral_zero, zero_add, D, e] using
        (hasDerivAt_heatConvolution_of_compactSupport_weakDivergence
          (F := (0 : Vec N → Vec m)) hu hcu (integrable_zero (Vec N) (Vec m) volume) hc₀
          hAi hcA hw x (pow_pos hs 2))
    have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
      change HasDerivAt ((id : ℝ → ℝ) ^ (2 : ℕ)) (2 * s) s
      simpa using (hasDerivAt_id s).pow 2
    first
    | exact hd.scomp s hp
    | exact hd.scomp hp
  have hbound (s : ℝ) (hs : 0 < s) : ‖(2 * s) • D (s ^ 2)‖ ≤ 2 * K * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * s)]
    calc
      _ ≤ (2 * s) * ((Real.sqrt (s ^ 2))⁻¹ * K * M) :=
        mul_le_mul_of_nonneg_left (hD _ (pow_pos hs 2)) (by positivity)
      _ = _ := by
        rw [Real.sqrt_sq hs.le]
        field_simp [hs.ne']
        <;> ring
  let b := Real.sqrt t
  have hb : 0 < b := Real.sqrt_pos.mpr ht
  have hseg (ε : ℝ) (hε : 0 < ε) (hεb : ε ≤ b) :
      ‖H b - H ε‖ ≤ (2 * K * M) * (b - ε) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment'
      (f' := fun s => (2 * s) • D (s ^ 2)) ?_ ?_ b (right_mem_Icc.mpr hεb)
    · intro s hs
      first
      | exact (hderiv s (hε.trans_le hs.1)).hasDerivWithinAt
      | exact hderiv s (hε.trans_le hs.1)
    · intro s hs
      exact hbound s (hε.trans_le hs.1)
  have htrace : Tendsto H (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (u x)) :=
    tendsto_heatConvolution_sq_at_integrable_continuous_point hu x hux
  have hright : Tendsto (fun ε : ℝ => (2 * K * M) * (b - ε))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 ((2 * K * M) * b)) := by
    have hcont : Continuous (fun ε : ℝ => (2 * K * M) * (b - ε)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    simpa only [sub_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : ‖H b - u x‖ ≤ (2 * K * M) * b := by
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub htrace).norm hright ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds hb)] with ε hε hεb
    exact hseg ε hε (le_of_lt hεb)
  simpa only [H, b, Real.sq_sqrt ht.le, K] using hlim

end Schauder
