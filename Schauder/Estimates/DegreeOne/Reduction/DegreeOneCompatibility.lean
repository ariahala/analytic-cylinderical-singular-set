import Schauder.Analysis.Holder.CylinderHolderAlgebra
import Schauder.Estimates.Translation.Trace.GradientSpineTrace
import Schauder.PDE.Radial.Cutoff.RadialLogCutoffLaplacianError

namespace Schauder

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology Interval ContDiff BigOperators

/-- The cylinder Hölder modulus gives a uniform modulus in the product metric. -/
private theorem compat_uniformContinuous {n : ℕ} {α : ℝ≥0}
    {V : Type*} [NormedAddCommGroup V] {f : Point n → V}
    (hα : 0 < α) (hα₁ : α < 1) (hf : cylHolder α 1 f < ⊤) :
    UniformContinuousOn f (cylinder n 1) := by
  have ha : 0 < (α : ℝ) := hα
  let modulus : ℝ → ℝ := fun t => (cylHolder α 1 f).toReal * (2 * t) ^ (α : ℝ)
  have hmodulus₀ : modulus 0 = 0 := by
    simp only [modulus, mul_zero, Real.zero_rpow ha.ne']
  have hbase : ContinuousAt (fun t : ℝ => 2 * t) 0 :=
    continuous_const.continuousAt.mul continuous_id.continuousAt
  have hmodulus : ContinuousAt modulus 0 :=
    continuous_const.continuousAt.mul (hbase.rpow_const (Or.inr ha.le))
  refine Metric.uniformContinuousOn_iff.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hmodulus ε hε
  refine ⟨δ, hδ, ?_⟩
  intro p hp q hq hpq
  have hd : dist (dist p q) 0 < δ := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have hrad : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have htan : ‖p.2 - q.2‖ ≤ dist p q := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_right _ _
  have hj : jointDist p q ≤ 2 * dist p q := by
    simpa only [jointDist, two_mul] using add_le_add hrad htan
  have hs : dist (modulus (dist p q)) (modulus 0) < ε := @hsmall (dist p q) hd
  rw [hmodulus₀, Real.dist_eq, sub_zero] at hs
  calc
    dist (f p) (f q) = ‖f p - f q‖ := dist_eq_norm _ _
    _ ≤ (cylHolder α 1 f).toReal * (jointDist p q) ^ (α : ℝ) :=
      norm_sub_le_cylHolder_mul_on hf hp hq
    _ ≤ modulus (dist p q) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (norm_nonneg _)) hj ha.le)
        ENNReal.toReal_nonneg
    _ ≤ |modulus (dist p q)| := le_abs_self _
    _ < ε := hs

private theorem compat_trace {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [CompleteSpace V] {f : Point n → V}
    (hf : UniformContinuousOn f (cylinder n 1))
    {y : Vec n} (hy : y ∈ Metric.ball (0 : Vec n) 1) :
    ∃ v, has_spine_value 1 f y v := by
  have hclosure : (0, y) ∈ closure (cylinder n 1) := by
    rw [cylinder, closure_prod_eq, closure_Ioo (ne_of_lt (zero_lt_one : (0 : ℝ) < 1))]
    exact ⟨⟨le_rfl, zero_le_one⟩, subset_closure hy⟩
  have hne : NeBot (𝓝[cylinder n 1] (0, y)) :=
    mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have hc : Cauchy (𝓝[cylinder n 1] (0, y)) := by
    apply (cauchy_nhds : Cauchy (𝓝 ((0, y) : Point n))).mono
    all_goals first | exact nhdsWithin_le_nhds | exact hne
  have hle : 𝓝[cylinder n 1] (0, y) ≤ 𝓟 (cylinder n 1) := inf_le_right
  have hmap : Cauchy (map f (𝓝[cylinder n 1] (0, y))) := by
    apply Cauchy.map_of_le <;> assumption
  rw [cauchy_map_iff_exists_tendsto] at hmap
  exact hmap

private noncomputable def compatProfile (k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * |t| - 1) * (|t| ^ k)⁻¹

private theorem compatProfile_zero (k : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    compatProfile k t = 0 := by
  unfold compatProfile
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private theorem compatProfile_smooth (k : ℕ) : ContDiff ℝ ∞ (compatProfile k) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have he : compatProfile k =ᶠ[𝓝 t]
        (fun s : ℝ => Real.smoothTransition (2 * (-s) - 1) * ((-s) ^ k)⁻¹) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp only [compatProfile, abs_of_neg (show s < 0 from hs)]
    have hh : ContDiffAt ℝ ∞
        (fun s : ℝ => Real.smoothTransition (2 * (-s) - 1) * ((-s) ^ k)⁻¹) t := by
      apply ContDiffAt.mul
      · exact Real.smoothTransition.contDiff.contDiffAt.comp t (by fun_prop)
      · exact (show ContDiffAt ℝ ∞ (fun s : ℝ => (-s) ^ k) t by fun_prop).inv
          (pow_ne_zero _ (neg_ne_zero.mpr ht.ne))
    first | exact hh.congr_of_eventuallyEq he | exact hh.congr_of_eventuallyEq he.symm
  · have he : compatProfile k =ᶠ[𝓝 (0 : ℝ)] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : 0 < (1 : ℝ) / 2)]
        with s hs
      apply compatProfile_zero
      apply le_of_lt
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    first
    | exact contDiffAt_const.congr_of_eventuallyEq he
    | exact contDiffAt_const.congr_of_eventuallyEq he.symm
  · have he : compatProfile k =ᶠ[𝓝 t]
        (fun s : ℝ => Real.smoothTransition (2 * s - 1) * (s ^ k)⁻¹) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp only [compatProfile, abs_of_pos (show 0 < s from hs)]
    have hh : ContDiffAt ℝ ∞
        (fun s : ℝ => Real.smoothTransition (2 * s - 1) * (s ^ k)⁻¹) t := by
      apply ContDiffAt.mul
      · exact Real.smoothTransition.contDiff.contDiffAt.comp t (by fun_prop)
      · exact (show ContDiffAt ℝ ∞ (fun s : ℝ => s ^ k) t by fun_prop).inv
          (pow_ne_zero _ ht.ne')
    first | exact hh.congr_of_eventuallyEq he | exact hh.congr_of_eventuallyEq he.symm

private noncomputable def compatScaled (k : ℕ) (a r : ℝ) : ℝ :=
  (a ^ k)⁻¹ * compatProfile k (r / a)

private theorem compatScaled_smooth (k : ℕ) (a : ℝ) :
    ContDiff ℝ ∞ (compatScaled k a) :=
  contDiff_const.mul ((compatProfile_smooth k).comp (by fun_prop))

private theorem compatScaled_pos_formula (k : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    compatScaled k a r = Real.smoothTransition (2 * (r / a) - 1) * (r ^ k)⁻¹ := by
  rw [compatScaled, compatProfile, abs_of_pos (div_pos hr ha), div_pow]
  field_simp [ha.ne', hr.ne'] <;> ring

private noncomputable def compatWeight (k : ℕ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ (k + 1) * (deriv (deriv g) r + ((k : ℝ) + 1) / r * deriv g r)

private theorem compat_deriv_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (deriv g) := by
  first
  | exact hg.deriv' (by simp)
  | exact hg.deriv (by simp)
  | exact hg.deriv'
  | exact hg.deriv

private theorem compatWeight_profile_eq_zero (k : ℕ) {t : ℝ} (ht : 0 < t)
    (hout : t ∉ Icc (1 / 2 : ℝ) 1) :
    compatWeight k (compatProfile k) t = 0 := by
  have hs := compatProfile_smooth k
  have hs' := compat_deriv_smooth hs
  by_cases hlo : t < 1 / 2
  · have hzero' : ∀ᶠ s in 𝓝 t, deriv (compatProfile k) s = 0 := by
      filter_upwards [Ioi_mem_nhds ht, Iio_mem_nhds hlo] with s hs₀ hs₁
      have hloc : compatProfile k =ᶠ[𝓝 s] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds (show 0 < s from hs₀),
          Iio_mem_nhds (show s < (1 / 2 : ℝ) from hs₁)] with u hu₀ hu₁
        exact compatProfile_zero k (by
          rw [abs_of_pos (show 0 < u from hu₀)]
          exact (show u < (1 / 2 : ℝ) from hu₁).le)
      first
      | simpa only [deriv_const] using hloc.deriv_eq
      | simpa only [deriv_const] using hloc.deriv_eq.symm
    have hsecond : deriv (deriv (compatProfile k)) t = 0 := by
      have he : deriv (compatProfile k) =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℝ)) := hzero'
      simpa only [deriv_const] using he.deriv_eq
    simp only [compatWeight, hsecond, hzero'.self_of_nhds, mul_zero, add_zero]
  · have hhi : 1 < t := by
      by_contra! h
      exact hout ⟨le_of_not_gt hlo, h⟩
    have hflux : (fun s : ℝ => s ^ (k + 1) * deriv (compatProfile k) s)
        =ᶠ[𝓝 t] (fun _ : ℝ => -(k : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hhi] with s hs₁
      have hs₀ : 0 < s := zero_lt_one.trans (show 1 < s from hs₁)
      have he : compatProfile k =ᶠ[𝓝 s] (fun u : ℝ => (u ^ k)⁻¹) := by
        filter_upwards [Ioi_mem_nhds (show 1 < s from hs₁)] with u hu
        have hu₁ : 1 < u := hu
        have hu₀ : 0 < u := zero_lt_one.trans hu₁
        rw [compatProfile, abs_of_pos hu₀,
          Real.smoothTransition.one_of_one_le (by linarith only [hu₁]), one_mul]
      have hd : HasDerivAt (fun u : ℝ => (u ^ k)⁻¹) _ s :=
        ((hasDerivAt_id s).pow k).inv (pow_ne_zero k hs₀.ne')
      rw [he.deriv_eq, hd.deriv]
      simp only [Pi.pow_apply, id_eq, mul_one]
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_sub_one, pow_succ' s (j + 1), pow_succ' s j]
        field_simp [hs₀.ne', pow_ne_zero j hs₀.ne'] <;> ring
    have hp : HasDerivAt
        (fun s : ℝ => s ^ (k + 1) * deriv (compatProfile k) s) _ t :=
      ((hasDerivAt_id t).pow (k + 1)).mul
        ((hs'.differentiable (by simp) t).hasDerivAt)
    have hzero := hflux.deriv_eq
    rw [hp.deriv, deriv_const] at hzero
    simp only [Pi.pow_apply, id_eq, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      mul_one] at hzero
    unfold compatWeight
    rw [mul_add, pow_succ t k]
    field_simp [ht.ne'] <;>
      first | linear_combination t * hzero | linear_combination hzero

private theorem compatWeight_scaled (k : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    compatWeight k (compatScaled k a) r =
      a⁻¹ * compatWeight k (compatProfile k) (r / a) := by
  have hg := compatProfile_smooth k
  have hg' := compat_deriv_smooth hg
  have hlin (s : ℝ) : HasDerivAt (fun x : ℝ => x / a) a⁻¹ s := by
    simpa only [id_eq, one_div] using (hasDerivAt_id s).div_const a
  have hfirst (s : ℝ) :
      deriv (compatScaled k a) s =
        (a ^ k)⁻¹ * (deriv (compatProfile k) (s / a) * a⁻¹) := by
    exact ((((hg.differentiable (by simp) (s / a)).hasDerivAt).comp s
      (hlin s)).const_mul ((a ^ k)⁻¹)).deriv
  have hsecond :
      deriv (deriv (compatScaled k a)) r =
        (a ^ k)⁻¹ * (deriv (deriv (compatProfile k)) (r / a) * a⁻¹) * a⁻¹ := by
    rw [show deriv (compatScaled k a) = _ from funext hfirst]
    exact (((((hg'.differentiable (by simp) (r / a)).hasDerivAt).comp r
      (hlin r)).mul_const a⁻¹).const_mul ((a ^ k)⁻¹)).deriv.trans (by ring)
  simp only [compatWeight, hfirst, hsecond, div_pow, pow_succ _ k]
  field_simp [ha.ne', hr.ne'] <;> ring

private theorem compat_profile_bound (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      |compatWeight k (compatProfile k) t| ≤ M := by
  have h₁ := (compat_deriv_smooth (compatProfile_smooth k)).continuous
  have h₂ := (compat_deriv_smooth (compat_deriv_smooth (compatProfile_smooth k))).continuous
  have hc : ContinuousOn (fun t => |compatWeight k (compatProfile k) t|)
      (Icc (1 / 2 : ℝ) 1) := by
    have hne (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) : t ≠ 0 :=
      ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1)
    unfold compatWeight
    exact ((continuous_id.pow _).continuousOn.mul
      (h₂.continuousOn.add ((continuousOn_const.div continuousOn_id hne).mul
        h₁.continuousOn))).abs
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun t ht =>
    (hB ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩

private noncomputable def compatCap (M a : ℝ) : ℝ → ℝ :=
  (Icc (a / 2) a).indicator (fun _ => M / a)

private theorem compat_scaled_bound (k : ℕ) {M a r : ℝ}
    (hM : ∀ t ∈ Icc (1 / 2 : ℝ) 1, |compatWeight k (compatProfile k) t| ≤ M)
    (ha : 0 < a) (hr : 0 < r) :
    |compatWeight k (compatScaled k a) r| ≤ compatCap M a r := by
  rw [compatWeight_scaled k ha hr, abs_mul, abs_of_nonneg (inv_nonneg.mpr ha.le)]
  have he : r / a ∈ Icc (1 / 2 : ℝ) 1 ↔ r ∈ Icc (a / 2) a := by
    simp only [mem_Icc, le_div_iff₀ ha, div_le_iff₀ ha, one_mul]
    rw [show (1 / 2 : ℝ) * a = a / 2 by ring]
  by_cases hh : r ∈ Icc (a / 2) a
  · rw [compatCap, indicator_of_mem hh]
    calc
      a⁻¹ * |compatWeight k (compatProfile k) (r / a)| ≤ a⁻¹ * M :=
        mul_le_mul_of_nonneg_left (hM _ (he.mpr hh)) (inv_nonneg.mpr ha.le)
      _ = M / a := by rw [div_eq_mul_inv, mul_comm]
  · rw [compatCap, indicator_of_notMem hh,
      compatWeight_profile_eq_zero k (div_pos hr ha) (fun h => hh (he.mp h)),
      abs_zero, mul_zero]

private theorem compat_dir_product {n : ℕ} (g : ℝ → ℝ) (b : Vec n → ℝ)
    (hg : Differentiable ℝ g) (hb : Differentiable ℝ b) (v p : Point n) :
    dirDeriv v (fun q : Point n => g q.1 * b q.2) p =
      (v.1 * deriv g p.1) * b p.2 + g p.1 * (fderiv ℝ b p.2) v.2 := by
  have h₁ := (hg p.1).hasDerivAt.hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ (Vec n)).hasFDerivAt
  have h₂ := (hb p.2).hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ ℝ (Vec n)).hasFDerivAt
  have hprod : HasFDerivAt (fun q : Point n => g q.1 * b q.2) _ p := h₁.mul h₂
  change (fderiv ℝ (fun q : Point n => g q.1 * b q.2) p) v = _
  rw [hprod.fderiv]
  simp [Function.comp_def, smul_eq_mul] <;> ring

private noncomputable def compatAxial {n : ℕ} (b : Vec n → ℝ) (x : Vec n) : ℝ :=
  ∑ i : Fin n,
    fderiv ℝ (fun w => fderiv ℝ b w (tangentDir i).2) x (tangentDir i).2

private theorem compat_axial_smooth {n : ℕ} {b : Vec n → ℝ}
    (hb : ContDiff ℝ ∞ b) (v : Vec n) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ b x v) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ b) := hb.fderiv_right (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp h)

private theorem compat_op_product {k n : ℕ} {g : ℝ → ℝ} {b : Vec n → ℝ}
    (hg : ContDiff ℝ ∞ g) (hb : ContDiff ℝ ∞ b) (p : Point n) :
    degreeOneOp k (fun q : Point n => g q.1 * b q.2) p * p.1 ^ (k + 1) =
      compatWeight k g p.1 * b p.2 + (p.1 ^ (k + 1) * g p.1) * compatAxial b p.2 := by
  have hdr : dirDeriv (radialDir n) (fun q : Point n => g q.1 * b q.2) =
      fun q => deriv g q.1 * b q.2 := by
    funext q
    rw [compat_dir_product g b (hg.differentiable (by simp))
      (hb.differentiable (by simp))]
    simp [radialDir]
  have hdt (i : Fin n) :
      dirDeriv (tangentDir i) (fun q : Point n => g q.1 * b q.2) =
      fun q => g q.1 * fderiv ℝ b q.2 (tangentDir i).2 := by
    funext q
    rw [compat_dir_product g b (hg.differentiable (by simp))
      (hb.differentiable (by simp))]
    simp [tangentDir]
  have hdr₂ :
      dirDeriv (radialDir n) (fun q : Point n => deriv g q.1 * b q.2) p =
        deriv (deriv g) p.1 * b p.2 := by
    rw [compat_dir_product (deriv g) b ((compat_deriv_smooth hg).differentiable (by simp))
      (hb.differentiable (by simp))]
    simp [radialDir]
  have hdt₂ (i : Fin n) :
      dirDeriv (tangentDir i) (fun q : Point n => g q.1 *
        fderiv ℝ b q.2 (tangentDir i).2) p =
        g p.1 * fderiv ℝ (fun x => fderiv ℝ b x (tangentDir i).2) p.2 (tangentDir i).2 := by
    rw [compat_dir_product g _ (hg.differentiable (by simp))
      ((compat_axial_smooth hb (tangentDir i).2).differentiable (by simp))]
    simp [tangentDir]
  unfold degreeOneOp compatWeight compatAxial
  rw [hdr, hdr₂]
  simp_rw [hdt, hdt₂, ← Finset.mul_sum, smul_eq_mul]
  ring

private theorem compat_box_integrable {n : ℕ} {s : Set ℝ} {u : Set (Vec n)}
    {F : ℝ → ℝ} {G : Vec n → ℝ}
    (hF : IntegrableOn F s) (hG : IntegrableOn G u) :
    IntegrableOn (fun p : Point n => F p.1 * G p.2) (s ×ˢ u) := by
  change Integrable _ ((volume.prod volume).restrict (s ×ˢ u))
  rw [← Measure.prod_restrict]
  exact hF.mul_prod hG

private theorem compat_box_integral {n : ℕ} (s : Set ℝ) (u : Set (Vec n))
    (F : ℝ → ℝ) (G : Vec n → ℝ) :
    (∫ p in s ×ˢ u, F p.1 * G p.2) = (∫ r in s, F r) * ∫ x in u, G x := by
  change (∫ p in s ×ˢ u, F p.1 * G p.2 ∂(volume.prod volume)) = _
  exact setIntegral_prod_mul _ _ _ _

private theorem compat_integrable_of_compact {n : ℕ} {F : Point n → ℝ}
    {K S : Set (Point n)} (hK : IsCompact K) (hKS : K ⊆ S) (hS : MeasurableSet S)
    (hc : ContinuousOn F S) (hz : ∀ p ∈ S, p ∉ K → F p = 0) :
    IntegrableOn F S := by
  have hKi : IntegrableOn F K := (hc.mono hKS).integrableOn_compact hK
  have hi : Integrable (K.indicator F) := (integrable_indicator_iff hK.measurableSet).mpr hKi
  apply hi.integrableOn.congr_fun _ hS
  intro p hp
  by_cases hk : p ∈ K
  · rw [indicator_of_mem hk]
  · rw [indicator_of_notMem hk, hz p hp hk]


/-- The contradiction is local in the axial variable. The two rescalings
cancel outside the outer annulus; each costs a bounded amount on the left
of the weak identity, independently of the inner radius. -/
private theorem compat_zero_of_trace {k n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {z f : Point n → V} (hz : ContinuousOn z (cylinder n 1)) (hZ : cylSup 1 z < ⊤)
    (hf : ContinuousOn f (cylinder n 1)) (hw : degree_one_weak k z f)
    {y : Vec n} (hy : y ∈ Metric.ball (0 : Vec n) 1) {v : V}
    (hv : has_spine_value 1 f y v) :
    v = 0 := by
  by_contra hv₀
  let L : V →L[ℝ] ℝ := innerSL ℝ v
  have hLv : 0 < L v := by
    change 0 < inner ℝ v v
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₀)
  let c : ℝ := L v / 2
  have hc : 0 < c := half_pos hLv
  have hcv : c < L v := by dsimp [c]; linarith
  have hlim : Tendsto (fun p => L (f p)) (𝓝[cylinder n 1] (0, y)) (𝓝 (L v)) :=
    L.continuous.continuousAt.tendsto.comp hv
  have hnear : ∀ᶠ p in 𝓝[cylinder n 1] (0, y), c < L (f p) :=
    hlim.eventually (Ioi_mem_nhds hcv)
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨ρ, hρ, hlocal⟩ := Metric.eventually_nhds_iff.mp hnear
  have hy' : dist y (0 : Vec n) < 1 := hy
  let d : ℝ := min (ρ / 2) (1 / 2)
  let R : ℝ := min d ((1 - dist y (0 : Vec n)) / 2)
  have hd : 0 < d := lt_min (half_pos hρ) (by norm_num)
  have hdρ : d < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hd₁ : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hR : 0 < R := lt_min hd (by linarith)
  have hRd : R ≤ d := min_le_left _ _
  have hball : Metric.closedBall y R ⊆ Metric.ball (0 : Vec n) 1 := by
    intro x hx
    change dist x y ≤ R at hx
    change dist x (0 : Vec n) < 1
    have hR' := min_le_right d ((1 - dist y (0 : Vec n)) / 2)
    linarith [dist_triangle x y (0 : Vec n)]
  let b : ContDiffBump y := ⟨R / 2, R, half_pos hR, by linarith⟩
  have hb : ContDiff ℝ ∞ (b : Vec n → ℝ) := b.contDiff
  have hbsupp : tsupport (b : Vec n → ℝ) ⊆ Metric.closedBall y R := by
    change tsupport (b : Vec n → ℝ) ⊆ Metric.closedBall y b.rOut
    first
    | rw [b.tsupport_eq]
    | change closure (Function.support (b : Vec n → ℝ)) ⊆ Metric.closedBall y b.rOut
      rw [b.support_eq]
      exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hbzero {x : Vec n} (hx : x ∉ Metric.closedBall y R) : b x = 0 := by
    by_contra hn
    exact hx (hbsupp (subset_closure (show x ∈ Function.support b from hn)))
  have hpos {p : Point n} (hp : p ∈ cylinder n 1) (hr : p.1 ≤ d)
      (hx : p.2 ∈ Metric.closedBall y R) : c ≤ L (f p) := by
    apply le_of_lt (hlocal ?_ hp)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos hp.1.1]
    exact ⟨hr.trans_lt hdρ, (hx.trans hRd).trans_lt hdρ⟩
  obtain ⟨M, hM₀, hM⟩ := compat_profile_bound k
  let A : Vec n → ℝ := compatAxial b
  have hAc : Continuous A := by
    unfold A compatAxial
    have hterm (i : Fin n) : Continuous (fun x : Vec n =>
        fderiv ℝ (fun w => fderiv ℝ (b : Vec n → ℝ) w (tangentDir i).2) x
          (tangentDir i).2) :=
      (compat_axial_smooth (compat_axial_smooth hb (tangentDir i).2)
        (tangentDir i).2).continuous
    exact continuous_finsetSum _ (fun i _ => hterm i)
  have hcompact : IsCompact (Metric.closedBall (0 : Vec n) 1) :=
    isCompact_closedBall (0 : Vec n) 1
  obtain ⟨B₀, hB₀⟩ := (hcompact.image_of_continuousOn hAc.abs.continuousOn).bddAbove
  let B := max B₀ 0
  have hB : ∀ x ∈ Metric.ball (0 : Vec n) 1, |A x| ≤ B := by
    intro x hx
    exact (hB₀ ⟨x, Metric.ball_subset_closedBall hx, rfl⟩).trans (le_max_left _ _)
  let Z : ℝ := ‖L‖ * (cylSup 1 z).toReal
  have hZ₀ : 0 ≤ Z := mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
  have hzL {p : Point n} (hp : p ∈ cylinder n 1) : |L (z p)| ≤ Z := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_toReal_cylSup hZ hp) (norm_nonneg _))
  let U : Set (Vec n) := Metric.ball 0 1
  let W : Set (Vec n) := Metric.ball y (R / 2)
  let J : Set ℝ := Ioo 0 1
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hW : MeasurableSet W := Metric.isOpen_ball.measurableSet
  have hJ : MeasurableSet J := measurableSet_Ioo
  have hUfin : volume U < ⊤ := measure_ball_lt_top
  have hWfin : volume W < ⊤ := measure_ball_lt_top
  have hWpos : 0 < (volume W).toReal := by
    exact ENNReal.toReal_pos
      (ne_of_gt (Metric.measure_ball_pos volume y (half_pos hR))) hWfin.ne
  have hUone : IntegrableOn (fun _ : Vec n => (1 : ℝ)) U :=
    integrableOn_const hUfin.ne
  suffices hineq : ∀ T : ℝ, 0 < T →
      c * (volume W).toReal * T ≤ Z * (M + B) * (volume U).toReal by
    let D := Z * (M + B) * (volume U).toReal
    have hC : 0 < c * (volume W).toReal := mul_pos hc hWpos
    let T := (|D| + 1) / (c * (volume W).toReal)
    have hT : 0 < T := div_pos (by linarith [abs_nonneg D]) hC
    have hh := hineq T hT
    change c * (volume W).toReal * T ≤ D at hh
    have hcancel : c * (volume W).toReal * T = |D| + 1 := by
      dsimp only [T]
      field_simp [hC.ne']
    rw [hcancel] at hh
    linarith [le_abs_self D]
  intro T hT
  let a := (d / 2) * Real.exp (-T)
  have ha : 0 < a := mul_pos (half_pos hd) (Real.exp_pos _)
  have had : a < d / 2 := by
    have he : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
    simpa only [mul_one, a] using mul_lt_mul_of_pos_left he (half_pos hd)
  have had' : a < d := had.trans (by linarith)
  let g : ℝ → ℝ := compatScaled k a - compatScaled k d
  have hg : ContDiff ℝ ∞ g := (compatScaled_smooth k a).sub (compatScaled_smooth k d)
  have hg' := compat_deriv_smooth hg
  have hge (r : ℝ) : g (-r) = g r := by
    simp only [g, Pi.sub_apply, compatScaled, compatProfile, neg_div, abs_neg]
  have hgr {r : ℝ} (hr : 0 < r) :
      r ^ k * g r =
        Real.smoothTransition (2 * (r / a) - 1) -
          Real.smoothTransition (2 * (r / d) - 1) := by
    simp only [g, Pi.sub_apply, compatScaled_pos_formula k ha hr,
      compatScaled_pos_formula k hd hr]
    field_simp [hr.ne'] <;> ring
  have hg_range {r : ℝ} (hr : 0 < r) : 0 ≤ r ^ k * g r ∧ r ^ k * g r ≤ 1 := by
    rw [hgr hr]
    have ht : r / d ≤ r / a := by
      exact div_le_div_of_nonneg_left hr.le ha had'.le
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith)),
      sub_le_iff_le_add.mpr ((Real.smoothTransition.le_one _).trans
        (by linarith [Real.smoothTransition.nonneg (2 * (r / d) - 1)]))⟩
  have hgplateau {r : ℝ} (hr : r ∈ Ioc a (d / 2)) : r ^ k * g r = 1 := by
    have hr₀ := ha.trans hr.1
    rw [hgr hr₀, Real.smoothTransition.one_of_one_le,
      Real.smoothTransition.zero_of_nonpos, sub_zero]
    · have hh := (div_le_iff₀ hd).2 (show r ≤ (1 / 2 : ℝ) * d by linarith [hr.2])
      linarith
    · have hh := (le_div_iff₀ ha).2 (show 1 * a ≤ r by simpa using hr.1.le)
      linarith
  have hgz {r : ℝ} (hr : |r| < a / 2 ∨ d < |r|) : g r = 0 := by
    rcases hr with h | h
    · have hzero (s : ℝ) (hs : 0 < s) (has : a ≤ s) :
          compatScaled k s r = 0 := by
        rw [compatScaled, compatProfile_zero k, mul_zero]
        rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
        linarith
      simp only [g, Pi.sub_apply, hzero a ha le_rfl, hzero d hd had'.le, sub_self]
    · have hp : 0 < |r| := hd.trans h
      have he : g r = g |r| := by
        rcases le_or_gt 0 r with hr | hr
        · rw [abs_of_nonneg hr]
        · rw [abs_of_neg hr, hge]
      rw [he]
      have h₁ : 1 ≤ |r| / a := (le_div_iff₀ ha).2 (by linarith)
      have h₂ : 1 ≤ |r| / d := (le_div_iff₀ hd).2 (by linarith)
      have hzero : |r| ^ k * g |r| = 0 := by
        rw [hgr hp, Real.smoothTransition.one_of_one_le (by linarith [h₁]),
          Real.smoothTransition.one_of_one_le (by linarith [h₂]), sub_self]
      exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hp.ne')
  let Φ : Point n → ℝ := fun p => g p.1 * b p.2
  let K : Set (Point n) := (Icc (-d) (-(a / 2)) ∪ Icc (a / 2) d) ×ˢ Metric.closedBall y R
  have hK : IsCompact K :=
    (isCompact_Icc.union isCompact_Icc).prod (isCompact_closedBall y R)
  have hΦ : ContDiff ℝ ∞ Φ :=
    (hg.comp contDiff_fst).mul (hb.comp contDiff_snd)
  have hΦsupp : tsupport Φ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra h
    apply hp
    change g p.1 * b p.2 = 0
    by_cases hx : p.2 ∈ Metric.closedBall y R
    · have hn : p.1 ∉ Icc (-d) (-(a / 2)) ∪ Icc (a / 2) d :=
        fun hr => h ⟨hr, hx⟩
      rw [hgz ?_, zero_mul]
      by_contra! hh
      apply hn
      rcases le_or_gt 0 p.1 with hp₀ | hp₀
      · rw [abs_of_nonneg hp₀] at hh
        exact Or.inr hh
      · rw [abs_of_neg hp₀] at hh
        exact Or.inl ⟨by linarith [hh.2], by linarith [hh.1]⟩
    · rw [hbzero hx, mul_zero]
  have hKdoubling : K ⊆ doubledUnit n := by
    intro p hp
    have hrad : -d ≤ p.1 ∧ p.1 ≤ d := by
      rcases hp.1 with h | h
      · exact ⟨h.1, by linarith [h.2]⟩
      · exact ⟨by linarith [h.1], h.2⟩
    change p ∈ Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : Vec n) 1
    exact ⟨⟨(neg_lt_neg hd₁).trans_le hrad.1, hrad.2.trans_lt hd₁⟩, hball hp.2⟩
  let φ : TestFunction (doubledUnit n) ℝ ⊤ := by
    refine ⟨Φ, ?_, ?_, ?_⟩
    all_goals first
      | exact hΦ
      | exact hΦsupp.trans hKdoubling
      | exact hK.of_isClosed_subset isClosed_closure hΦsupp
  have heven : ∀ p : Point n, φ (-p.1, p.2) = φ p := by
    intro p
    change g (-p.1) * b p.2 = g p.1 * b p.2
    rw [hge]
  let F : Point n → ℝ := fun p => L (z p) *
    degreeOneOp k Φ p * p.1 ^ (k + 1)
  let G : Point n → ℝ := fun p => L (f p) * Φ p * p.1 ^ ((k : ℤ) - 1)
  have hw' : (∫ p in cylinder n 1, F p) = ∫ p in cylinder n 1, G p :=
    hw φ heven L
  have hsplit (p : Point n) :
      F p = L (z p) * (compatWeight k g p.1 * b p.2 +
        (p.1 ^ (k + 1) * g p.1) * A p.2) := by
    unfold F
    rw [mul_assoc, compat_op_product hg hb]
  have hWsub (r : ℝ) : compatWeight k g r =
      compatWeight k (compatScaled k a) r - compatWeight k (compatScaled k d) r := by
    have hda := (compatScaled_smooth k a).differentiable (by simp)
    have hdd := (compatScaled_smooth k d).differentiable (by simp)
    have he : deriv g = deriv (compatScaled k a) - deriv (compatScaled k d) := by
      funext s
      exact ((hda s).hasDerivAt.sub (hdd s).hasDerivAt).deriv
    unfold compatWeight
    rw [he]
    rw [(((compat_deriv_smooth (compatScaled_smooth k a)).differentiable
      (by simp) r).hasDerivAt.sub
      (((compat_deriv_smooth (compatScaled_smooth k d)).differentiable
        (by simp) r).hasDerivAt)).deriv]
    simp only [Pi.sub_apply]
    ring
  have hmajor {p : Point n} (hp : p ∈ cylinder n 1) :
      |F p| ≤ Z * (compatCap M a p.1 + compatCap M d p.1 + B) := by
    have hr : 0 < p.1 := hp.1.1
    have hr₁ : p.1 ≤ 1 := hp.1.2.le
    have hRad : |compatWeight k g p.1| ≤ compatCap M a p.1 + compatCap M d p.1 := by
      rw [hWsub]
      exact (abs_sub _ _).trans (add_le_add
        (compat_scaled_bound k hM ha hr) (compat_scaled_bound k hM hd hr))
    have hθ : |p.1 ^ (k + 1) * g p.1| ≤ 1 := by
      rw [pow_succ' p.1 k, mul_assoc, abs_mul, abs_of_pos hr,
        abs_of_nonneg (hg_range hr).1]
      calc
        p.1 * (p.1 ^ k * g p.1) ≤ p.1 * 1 :=
          mul_le_mul_of_nonneg_left (hg_range hr).2 hr.le
        _ ≤ 1 := by simpa only [mul_one] using hr₁
    rw [hsplit, abs_mul]
    apply mul_le_mul (hzL hp) _ (abs_nonneg _) hZ₀
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hb₀ : 0 ≤ b p.2 := b.nonneg
      have hb₁ : b p.2 ≤ 1 := by
        first | exact b.le_one | exact b.le_one _
      rw [abs_mul, abs_of_nonneg hb₀]
      exact (mul_le_mul_of_nonneg_left hb₁ (abs_nonneg _)).trans
        (by simpa only [mul_one] using hRad)
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hθ (abs_nonneg _)).trans
        (by simpa only [one_mul] using hB p.2 hp.2)
  have hS : MeasurableSet (cylinder n 1) := hJ.prod hU
  let Kpos : Set (Point n) := Icc (a / 2) d ×ˢ Metric.closedBall y R
  have hKpos : IsCompact Kpos := isCompact_Icc.prod (isCompact_closedBall y R)
  have hKposS : Kpos ⊆ cylinder n 1 := by
    intro p hp
    exact ⟨⟨(half_pos ha).trans_le hp.1.1, hp.1.2.trans_lt hd₁⟩, hball hp.2⟩
  have hFcont : ContinuousOn F (cylinder n 1) := by
    have hder := hg'.continuous
    have hder₂ := (compat_deriv_smooth hg').continuous
    have hh : ContinuousOn (fun p : Point n => compatWeight k g p.1) (cylinder n 1) := by
      have hne (p : Point n) (hp : p ∈ cylinder n 1) : p.1 ≠ 0 := hp.1.1.ne'
      unfold compatWeight
      exact ((continuous_fst.pow _).continuousOn.mul
        ((hder₂.comp continuous_fst).continuousOn.add
          ((continuousOn_const.div continuous_fst.continuousOn hne).mul
            (hder.comp continuous_fst).continuousOn)))
    rw [show F = _ from funext hsplit]
    exact (L.continuous.comp_continuousOn hz).mul
      ((hh.mul (hb.continuous.comp continuous_snd).continuousOn).add
        (((continuous_fst.pow _).mul (hg.continuous.comp continuous_fst)).continuousOn.mul
          (hAc.comp continuous_snd).continuousOn))
  have hGcont : ContinuousOn G (cylinder n 1) := by
    apply ((L.continuous.comp_continuousOn hf).mul hΦ.continuous.continuousOn).mul
    have hrad_ne (p : Point n) (hp : p ∈ cylinder n 1) : p.1 ≠ 0 := hp.1.1.ne'
    have hpow : ContinuousOn (fun p : Point n => p.1 ^ k) (cylinder n 1) :=
      (continuous_fst.pow k).continuousOn
    have hinv : ContinuousOn (fun p : Point n => p.1⁻¹) (cylinder n 1) :=
      continuous_fst.continuousOn.inv₀ hrad_ne
    change ContinuousOn (fun p : Point n => p.1 ^ ((k : ℤ) - 1)) (cylinder n 1)
    refine (hpow.mul hinv).congr ?_
    intro p hp
    simp only [zpow_sub₀ (hrad_ne p hp), zpow_natCast, zpow_one, div_eq_mul_inv,
      Pi.mul_apply]
  have hOff {p : Point n} (hp : p ∈ cylinder n 1) (hk : p ∉ Kpos) : p ∉ tsupport Φ := by
    intro hs
    have h := hΦsupp hs
    rcases h.1 with hneg | hpos
    · linarith [hp.1.1, hneg.2]
    · exact hk ⟨hpos, h.2⟩
  have hFi : IntegrableOn F (cylinder n 1) := by
    apply compat_integrable_of_compact hKpos hKposS hS hFcont
    intro p hp hk
    have hloc' (u : Point n) : dirDeriv u Φ =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (hOff hp hk)] with q hq
      have hq' : Φ =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with w hw
        by_contra hn
        exact hw (subset_closure (show w ∈ Function.support Φ from hn))
      change (fderiv ℝ Φ q) u = 0
      rw [hq'.fderiv_eq]
      change (fderiv ℝ (Function.const (Point n) (0 : ℝ)) q) u = 0
      simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply]
    have hsecond (u : Point n) : dirDeriv u (dirDeriv u Φ) p = 0 := by
      change (fderiv ℝ (dirDeriv u Φ) p) u = 0
      rw [(hloc' u).fderiv_eq]
      change (fderiv ℝ (Function.const (Point n) (0 : ℝ)) p) u = 0
      simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply]
    simp only [F, degreeOneOp, hsecond, (hloc' (radialDir n)).self_of_nhds,
      smul_zero, Finset.sum_const_zero, add_zero, mul_zero, zero_mul]
  have hGi : IntegrableOn G (cylinder n 1) := by
    apply compat_integrable_of_compact hKpos hKposS hS hGcont
    intro p hp hk
    have hzero : Φ p = 0 := by
      by_contra hn
      exact hOff hp hk (subset_closure (show p ∈ Function.support Φ from hn))
    simp only [G, hzero, mul_zero, zero_mul]
  have hcap {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
      IntegrableOn (compatCap M s) J ∧ (∫ r in J, compatCap M s r) = M / 2 := by
    have hsub : Icc (s / 2) s ⊆ J := fun r hr =>
      ⟨(half_pos hs).trans_le hr.1, hr.2.trans_lt hs₁⟩
    have hfin : volume (Icc (s / 2) s) < ⊤ := by simp [Real.volume_Icc]
    constructor
    · exact ((integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const hfin.ne)).integrableOn
    · rw [compatCap, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub,
        setIntegral_const]
      change (volume (Icc (s / 2) s)).toReal • (M / s) = M / 2
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hs]), smul_eq_mul]
      field_simp [hs.ne'] <;> ring
  obtain ⟨hca, hca'⟩ := hcap ha (had'.trans hd₁)
  obtain ⟨hcd, hcd'⟩ := hcap hd hd₁
  let Q : ℝ → ℝ := fun r => Z * (compatCap M a r + compatCap M d r + B)
  have hBi : IntegrableOn (fun _ : ℝ => B) J := by
    apply integrableOn_const <;> simp [J, Real.volume_Ioo]
  have hQi : IntegrableOn Q J :=
    ((hca.add hcd).add hBi).const_mul Z
  have hBint : (∫ r in J, B) = B := by
    have hvol : volume J = 1 := by
      simp only [J, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    rw [setIntegral_const]
    change (volume J).toReal • B = B
    rw [hvol, ENNReal.toReal_one, one_smul]
  have hUint : (∫ x in U, (1 : ℝ)) = (volume U).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_one] <;> rfl
  have hQint : (∫ r in J, Q r) = Z * (M + B) := by
    change (∫ r in J, Z * (compatCap M a r + compatCap M d r + B)) = _
    calc
      (∫ r in J, Z * (compatCap M a r + compatCap M d r + B)) =
          Z * (∫ r in J, compatCap M a r + compatCap M d r + B) := by
        rw [integral_const_mul]
      _ = Z * (((∫ r in J, compatCap M a r) + (∫ r in J, compatCap M d r)) + B) := by
        apply congrArg (fun x : ℝ => Z * x)
        calc
          (∫ r in J, compatCap M a r + compatCap M d r + B) =
              (∫ r in J, compatCap M a r + compatCap M d r) + (∫ _ in J, B) :=
            integral_add (hca.add hcd) hBi
          _ = ((∫ r in J, compatCap M a r) + (∫ r in J, compatCap M d r)) + B :=
            congrArg₂ (fun x y : ℝ => x + y) (integral_add hca hcd) hBint
      _ = Z * (M + B) := by
        rw [hca', hcd']
        ring
  have hleft : (∫ p in cylinder n 1, F p) ≤ Z * (M + B) * (volume U).toReal := by
    have hi := compat_box_integrable hQi hUone
    calc
      (∫ p in cylinder n 1, F p) ≤ ∫ p in J ×ˢ U, Q p.1 * (1 : ℝ) := by
        apply setIntegral_mono_on hFi hi hS
        intro p hp
        rw [mul_one]
        exact (le_abs_self _).trans (hmajor hp)
      _ = (∫ r in J, Q r) * (∫ x in U, (1 : ℝ)) :=
        compat_box_integral J U Q (fun _ => 1)
      _ = Z * (M + B) * (volume U).toReal := by rw [hQint, hUint]
  let P := Ioc a (d / 2)
  let Rhs : ℝ → ℝ := P.indicator (fun r => c * r⁻¹)
  let I : Vec n → ℝ := W.indicator (fun _ => 1)
  have hPsub : P ⊆ J := fun r hr =>
    ⟨ha.trans hr.1, hr.2.trans_lt (by linarith)⟩
  have hWi : IntegrableOn I U := ((integrable_indicator_iff hW).mpr
    (integrableOn_const hWfin.ne)).integrableOn
  have hRhalf : R / 2 ≤ R := div_le_self hR.le (by norm_num)
  have hWhalf {x : Vec n} (hx : x ∈ W) : dist x y ≤ R / 2 :=
    (show dist x y < R / 2 from hx).le
  have hWsub : W ⊆ U := fun x hx =>
    hball (show dist x y ≤ R from (hWhalf hx).trans hRhalf)
  have hPi : IntegrableOn (fun r : ℝ => c * r⁻¹) P := by
    have hi : ContinuousOn (fun r : ℝ => c * r⁻¹) (Icc a (d / 2)) :=
      continuousOn_const.mul (continuousOn_id.inv₀ (fun r hr => (ha.trans_le hr.1).ne'))
    exact (hi.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hRi : IntegrableOn Rhs J :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr hPi).integrableOn
  have hRint : (∫ r in J, Rhs r) = c * T := by
    change (∫ r in J, P.indicator (fun s : ℝ => c * s⁻¹) r) = c * T
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hPsub,
      integral_const_mul]
    congr 1
    change (∫ r in Ioc a (d / 2), r⁻¹) = T
    rw [← intervalIntegral.integral_of_le had.le]
    have hlog : Real.log ((d / 2) / a) = T := by
      rw [Real.log_div (half_pos hd).ne' ha.ne']
      change Real.log (d / 2) - Real.log ((d / 2) * Real.exp (-T)) = T
      rw [Real.log_mul (half_pos hd).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    first
    | rw [integral_inv_of_pos ha had.le, hlog]
    | rw [intervalIntegral.integral_inv_of_pos ha had.le, hlog]
    | rw [integral_inv_of_pos ha (half_pos hd)]
      first
      | exact hlog
      | rwa [Real.log_div (half_pos hd).ne' ha.ne'] at hlog
    | rw [intervalIntegral.integral_inv_of_pos ha (half_pos hd)]
      first
      | exact hlog
      | rwa [Real.log_div (half_pos hd).ne' ha.ne'] at hlog
  have hIint : (∫ x in U, I x) = (volume W).toReal := by
    change (∫ x in U, W.indicator (fun _ : Vec n => (1 : ℝ)) x) = (volume W).toReal
    rw [setIntegral_indicator hW, inter_eq_right.mpr hWsub, setIntegral_const,
      smul_eq_mul, mul_one] <;> rfl
  have hright : c * (volume W).toReal * T ≤ ∫ p in cylinder n 1, G p := by
    have hi := compat_box_integrable hRi hWi
    have hmono : (∫ p in J ×ˢ U, Rhs p.1 * I p.2) ≤ ∫ p in cylinder n 1, G p := by
      apply setIntegral_mono_on hi hGi hS
      intro p hp
      have hr : 0 < p.1 := hp.1.1
      have hfct : G p = (L (f p) * b p.2) * (p.1 ^ k * g p.1) * p.1⁻¹ := by
        simp only [G, Φ, zpow_sub₀ hr.ne', zpow_natCast, zpow_one, div_eq_mul_inv]
        ring
      have hnonneg : 0 ≤ G p := by
        rw [hfct]
        by_cases hx : p.2 ∈ Metric.closedBall y R
        · by_cases hpd : p.1 ≤ d
          · exact mul_nonneg (mul_nonneg (mul_nonneg (hc.le.trans (hpos hp hpd hx))
                (show 0 ≤ b p.2 from b.nonneg)) (hg_range hr).1) (inv_nonneg.mpr hr.le)
          · rw [hgz (Or.inr (by simpa only [abs_of_pos hr] using lt_of_not_ge hpd))]
            simp only [mul_zero, zero_mul, le_refl]
        · rw [hbzero hx]
          simp only [mul_zero, zero_mul, le_refl]
      change P.indicator (fun r : ℝ => c * r⁻¹) p.1 *
        W.indicator (fun _ : Vec n => (1 : ℝ)) p.2 ≤ G p
      by_cases hpr : p.1 ∈ P
      · by_cases hpx : p.2 ∈ W
        · rw [indicator_of_mem hpr, indicator_of_mem hpx, mul_one, hfct,
            hgplateau hpr, mul_one]
          have hb₁ : b p.2 = 1 := by
            have hclosed : p.2 ∈ Metric.closedBall y b.rIn := hWhalf hpx
            first
            | exact b.one_of_mem_closedBall hclosed
            | exact b.eq_one hclosed
          rw [hb₁, mul_one]
          have hdhalf : d / 2 ≤ d := div_le_self hd.le (by norm_num)
          exact mul_le_mul_of_nonneg_right
            (hpos hp (hpr.2.trans hdhalf) (hWhalf hpx |>.trans hRhalf))
            (inv_nonneg.mpr hr.le)
        · simpa only [indicator_of_notMem hpx, mul_zero] using hnonneg
      · simpa only [indicator_of_notMem hpr, zero_mul] using hnonneg
    rw [compat_box_integral J U Rhs I, hRint, hIint] at hmono
    convert hmono using 1 <;> ring
  calc
    c * (volume W).toReal * T ≤ ∫ p in cylinder n 1, G p := hright
    _ = ∫ p in cylinder n 1, F p := hw'.symm
    _ ≤ Z * (M + B) * (volume U).toReal := hleft

theorem degree_one_forcing_zero_spine :
∀ {k n : ℕ} {α : ℝ≥0} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hα : 0 < α) (hα₁ : α < 1)
    {z f : Point n → V},
    ContDiffOn ℝ 2 z (cylinder n 1) → cylSup 1 z < ⊤ → cylHolder α 1 f < ⊤ →
    (∀ p ∈ cylinder n 1, degreeOneOp k z p = (p.1 ^ 2)⁻¹ • f p) →
    degree_one_weak k z f →
    ∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 f y 0 := by
  intro k n α V _ _ _ _ _ hα hα₁ z f hz hZ hf _ hw y hy
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hu := compat_uniformContinuous hα hα₁ hf
  obtain ⟨v, hv⟩ := compat_trace hu hy
  have hzero := compat_zero_of_trace hz.continuousOn hZ hu.continuousOn hw hy hv
  simpa only [hzero] using hv

end Schauder
