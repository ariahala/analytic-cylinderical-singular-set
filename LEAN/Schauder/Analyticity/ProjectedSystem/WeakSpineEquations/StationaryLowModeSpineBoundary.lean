import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakTest

/-!
# Spine boundary terms for the low modes

The boundary terms in the proof of Proposition 2.9 are weighted Green fluxes
on the lower radial face. The annular estimates for the modes imply that
these terms vanish as that face approaches the spine.
-/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lower radial face term for the weighted Green identity obtained by
testing the mode against the operator on `φ`. -/
def lowModeSpineBoundary (m : ℕ) (R : ℝ) (u : Point n → E)
    (φ : Point n → ℝ) (r : ℝ) : E :=
  ∫ y in Metric.ball (0 : Vec n) R,
    r ^ m • (φ (r, y) • dirDeriv (radialDir n) u (r, y) -
      dirDeriv (radialDir n) φ (r, y) • u (r, y))

/-- A bound for the Green flux when the radial derivative of the mode
can grow as `r⁻ᵇ`. -/
theorem norm_lowModeSpineBoundary_le {m b : ℕ} (hbm : b ≤ m) {R r : ℝ}
    (hr : 0 < r) (u : Point n → E) (φ : Point n → ℝ)
    {U D T T' : ℝ}
    (hu : ∀ y ∈ Metric.ball (0 : Vec n) R, ‖u (r, y)‖ ≤ U)
    (hd : ∀ y ∈ Metric.ball (0 : Vec n) R,
      r ^ b * ‖dirDeriv (radialDir n) u (r, y)‖ ≤ D)
    (hφ : ∀ y ∈ Metric.ball (0 : Vec n) R, ‖φ (r, y)‖ ≤ T)
    (hφ' : ∀ y ∈ Metric.ball (0 : Vec n) R, ‖dirDeriv (radialDir n) φ (r, y)‖ ≤ T') :
    ‖lowModeSpineBoundary m R u φ r‖ ≤
      (r ^ (m - b) * (T * D) + r ^ m * (T' * U)) * volume.real (Metric.ball (0 : Vec n) R) := by
  have hvol : volume (Metric.ball (0 : Vec n) R) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : Vec n) R).measure_lt_top
  apply norm_setIntegral_le_of_norm_le_const hvol
  intro y hy
  have h₁ := mul_le_mul (hφ y hy) (hd y hy)
    (mul_nonneg (pow_nonneg hr.le _) (norm_nonneg _))
    ((norm_nonneg _).trans (hφ y hy))
  have h₂ := mul_le_mul (hφ' y hy) (hu y hy) (norm_nonneg _)
    ((norm_nonneg _).trans (hφ' y hy))
  have hp : r ^ m = r ^ (m - b) * r ^ b := by rw [← pow_add, Nat.sub_add_cancel hbm]
  calc
    _ = r ^ m * ‖φ (r, y) • dirDeriv (radialDir n) u (r, y) -
        dirDeriv (radialDir n) φ (r, y) • u (r, y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _)]
    _ ≤ r ^ m * (‖φ (r, y) • dirDeriv (radialDir n) u (r, y)‖ +
        ‖dirDeriv (radialDir n) φ (r, y) • u (r, y)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hr.le _)
    _ = r ^ (m - b) * (‖φ (r, y)‖ * (r ^ b * ‖dirDeriv (radialDir n) u (r, y)‖)) +
        r ^ m * (‖dirDeriv (radialDir n) φ (r, y)‖ * ‖u (r, y)‖) := by
      simp only [norm_smul, mul_add]
      nth_rw 1 [hp]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hr.le _))
      (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hr.le _))

/-- When `b < m`, the annular value and derivative bounds on the mode force
the Green flux for every smooth compact test to vanish at the spine. -/
theorem tendsto_lowModeSpineBoundary_zero {m b : ℕ} (hbm : b < m) {R : ℝ} (hR : 0 < R)
    (u : Point n → E) (φ : TestFunction (doubledCylinder n R) ℝ ⊤)
    {U D : ℝ}
    (hu : ∀ p ∈ cylinder n R, ‖u p‖ ≤ U)
    (hd : ∀ p ∈ cylinder n R, p.1 ^ b * ‖dirDeriv (radialDir n) u p‖ ≤ D) :
    Tendsto (lowModeSpineBoundary m R u (fun p => φ p)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨T, hφ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  have hφ'smooth : Continuous (dirDeriv (radialDir n) (fun p => φ p)) :=
    ((φ.contDiff.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hφ'compact : HasCompactSupport (dirDeriv (radialDir n) (fun p => φ p)) :=
    φ.hasCompactSupport.fderiv_apply ℝ (radialDir n)
  obtain ⟨T', hφ'⟩ := hφ'compact.exists_bound_of_continuous hφ'smooth
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall : Tendsto (fun r : ℝ =>
      (r ^ (m - b) * (T * D) + r ^ m * (T' * U)) * volume.real (Metric.ball (0 : Vec n) R))
      (𝓝[>] 0) (𝓝 0) := by
    have hm : m ≠ 0 := by omega
    have hmb : m - b ≠ 0 := by omega
    simpa only [zero_pow hmb, zero_pow hm, zero_mul, add_zero] using
      ((((hr.pow (m - b)).mul_const (T * D)).add ((hr.pow m).mul_const (T' * U))).mul_const
        (volume.real (Metric.ball (0 : Vec n) R)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hrR : ∀ᶠ r : ℝ in 𝓝[>] 0, r < R := hr.eventually (Iio_mem_nhds hR)
  filter_upwards [hrpos, hrR] with r hr0 hrR
  exact norm_lowModeSpineBoundary_le hbm.le hr0 u (fun p => φ p)
    (fun y hy => hu (r, y) ⟨⟨hr0, hrR⟩, hy⟩)
    (fun y hy => hd (r, y) ⟨⟨hr0, hrR⟩, hy⟩)
    (fun y _ => hφ (r, y)) (fun y _ => hφ' (r, y))

/-- The ordinary derivative estimate on the translation mode removes its
weighted Green term on the lower radial face. -/
theorem tendsto_translationSpineBoundary_zero {k : ℕ} (hk : 2 ≤ k) {R : ℝ} (hR : 0 < R)
    (u : Point n → E) (φ : TestFunction (doubledCylinder n R) ℝ ⊤)
    {U D : ℝ}
    (hu : ∀ p ∈ cylinder n R, ‖u p‖ ≤ U)
    (hd : ∀ p ∈ cylinder n R, ‖dirDeriv (radialDir n) u p‖ ≤ D) :
    Tendsto (lowModeSpineBoundary (k - 1) R u (fun p => φ p)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_lowModeSpineBoundary_zero (b := 0) (by omega) hR u φ hu
    (fun p hp => by simpa only [pow_zero, one_mul] using hd p hp)

/-- The radius-weighted derivative estimate on the degree-one mode removes
its weighted Green term on the lower radial face. -/
theorem tendsto_degreeOneSpineBoundary_zero {k : ℕ} (hk : 2 ≤ k) {R : ℝ} (hR : 0 < R)
    (u : Point n → E) (φ : TestFunction (doubledCylinder n R) ℝ ⊤)
    {U D : ℝ}
    (hu : ∀ p ∈ cylinder n R, ‖u p‖ ≤ U)
    (hd : ∀ p ∈ cylinder n R, p.1 * ‖dirDeriv (radialDir n) u p‖ ≤ D) :
    Tendsto (lowModeSpineBoundary (k + 1) R u (fun p => φ p)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_lowModeSpineBoundary_zero (b := 1) (by omega) hR u φ hu
    (fun p hp => by simpa only [pow_one] using hd p hp)

/-- A compact test and its first derivatives vanish outside a strictly smaller
doubled cylinder. This leaves an interior collar for the outer faces in
Green's formula. -/
theorem exists_lowModeTest_collar {R : ℝ} (hR : 0 < R)
    (φ : TestFunction (doubledCylinder n R) ℝ ⊤) :
    ∃ S : ℝ, 0 < S ∧ S < R ∧
      ∀ p : Point n, p ∉ (doubledCylinder n S : Set (Point n)) →
        φ p = 0 ∧ fderiv ℝ (fun q => φ q) p = 0 := by
  let K := insert (0 : Point n) (tsupport (fun p => φ p))
  have hK : IsCompact K := φ.hasCompactSupport.insert _
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn (insert_nonempty _ _)
    (continuous_norm.continuousOn : ContinuousOn (fun p : Point n => ‖p‖) K)
  have hqR : ‖q‖ < R := by
    rcases (show q = 0 ∨ q ∈ tsupport (fun p => φ p) from hq) with rfl | hq'
    · simpa only [norm_zero] using hR
    · have hqD := φ.tsupport_subset hq'
      have hr : -R < q.1 ∧ q.1 < R := hqD.1
      have hy : ‖q.2‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hqD.2
      rw [Prod.norm_def, max_lt_iff]
      exact ⟨abs_lt.mpr hr, hy⟩
  obtain ⟨S, hqS, hSR⟩ := exists_between hqR
  refine ⟨S, (norm_nonneg q).trans_lt hqS, hSR, fun p hp => ?_⟩
  have hps : p ∉ tsupport (fun p => φ p) := by
    intro hp'
    have hbound : ‖p‖ ≤ ‖q‖ := hmax (mem_insert_of_mem _ hp')
    have hpS : ‖p‖ < S := hbound.trans_lt hqS
    rw [Prod.norm_def, max_lt_iff] at hpS
    exact hp ⟨abs_lt.mp hpS.1, by simpa only [Metric.mem_ball, dist_zero_right] using hpS.2⟩
  exact ⟨image_eq_zero_of_notMem_tsupport hps, fderiv_of_notMem_tsupport ℝ hps⟩

/-- Evenness gives first-order radial vanishing of the test derivative, so the
`r⁻¹ ∂ᵣφ` term in the model operators remains bounded at the spine. -/
theorem exists_norm_radialDeriv_lowModeTest_le {R : ℝ}
    (φ : TestFunction (doubledCylinder n R) ℝ ⊤)
    (hEven : ∀ p : Point n, φ (-p.1, p.2) = φ p) :
    ∃ C : ℝ, ∀ p : Point n, ‖dirDeriv (radialDir n) (fun q => φ q) p‖ ≤ C * ‖p.1‖ := by
  let f : Point n → ℝ := fun p => φ p
  let F : Point n → ℝ := dirDeriv (radialDir n) f
  let ρ : Point n →L[ℝ] Point n :=
    (-(ContinuousLinearMap.fst ℝ ℝ (Vec n))).prod (ContinuousLinearMap.snd ℝ ℝ (Vec n))
  have hρ (p : Point n) : ρ p = (-p.1, p.2) := rfl
  have hρf : f ∘ ρ = f := by
    funext p
    change f (ρ p) = f p
    rw [hρ]
    exact hEven p
  have hzero (y : Vec n) : F (0, y) = 0 := by
    let p : Point n := (0, y)
    have hp : ρ p = p := by simp only [hρ, p, neg_zero]
    have hf' : HasFDerivAt f (fderiv ℝ f p) (ρ p) := by
      rw [hp]
      exact (φ.contDiff.differentiable (by simp) p).hasFDerivAt
    have hcomp := (hf'.comp p ρ.hasFDerivAt).fderiv
    rw [hρf] at hcomp
    have hc := congrArg (fun D : Point n →L[ℝ] ℝ => D (radialDir n)) hcomp
    have hd : ρ (radialDir n) = -radialDir n := by simp [hρ, radialDir]
    have hneg : F p = - F p := by
      simpa only [F, dirDeriv, ContinuousLinearMap.comp_apply, hd, map_neg] using hc
    linarith only [hneg]
  have hF : ContDiff ℝ 1 F :=
    (φ.contDiff.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hc : HasCompactSupport F := φ.hasCompactSupport.fderiv_apply ℝ (radialDir n)
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hF.fderiv_right (m := 0) (by norm_num)).continuous
  refine ⟨C, fun p => ?_⟩
  have hle := (convex_univ : Convex ℝ (univ : Set (Point n))).norm_image_sub_le_of_norm_fderiv_le
    (f := F) (fun q _ => hF.differentiable (by norm_num) q) (fun q _ => hC q)
    (mem_univ ((0, p.2) : Point n)) (mem_univ p)
  change ‖F p‖ ≤ C * ‖p.1‖
  simpa only [hzero, sub_zero, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self,
    norm_zero, max_eq_left (norm_nonneg p.1)] using hle

private def lowModeTruncatedCylinder (n : ℕ) (R r : ℝ) : Set (Point n) :=
  cylinder n R ∩ {p : Point n | r < p.1}

set_option maxHeartbeats 400000 in
private theorem tendsto_lowModeTruncatedIntegral [CompleteSpace E] {R : ℝ}
    (r : ℕ → ℝ) (hanti : Antitone r) (hr : Tendsto r atTop (𝓝 0))
    (f : Point n → E) (hf : IntegrableOn f (cylinder n R)) :
    Tendsto (fun i => ∫ p in lowModeTruncatedCylinder n R (r i), f p) atTop
      (𝓝 (∫ p in cylinder n R, f p)) := by
  let s (i : ℕ) := lowModeTruncatedCylinder n R (r i)
  have hsm (i : ℕ) : MeasurableSet (s i) :=
    (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet).inter
      (measurableSet_lt measurable_const measurable_fst)
  have hs : Monotone s := fun i j hij p hp => ⟨hp.1, (hanti hij).trans_lt hp.2⟩
  have hunion : (⋃ i, s i) = cylinder n R := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact hi.1
    · intro hp
      have hpos : 0 < p.1 := hp.1.1
      obtain ⟨i, hi⟩ := (hr.eventually (Iio_mem_nhds hpos)).exists
      exact mem_iUnion.mpr ⟨i, hp, hi⟩
  have hfi : IntegrableOn f (⋃ i, s i) := hunion.symm ▸ hf
  simpa only [hunion] using tendsto_setIntegral_of_monotone hsm hs hfi

set_option maxHeartbeats 400000 in
private theorem lowMode_weakIntegral_eq_of_truncations [CompleteSpace E] {R : ℝ} (hR : 0 < R)
    (left right : Point n → E)
    (hleft : IntegrableOn left (cylinder n R)) (hright : IntegrableOn right (cylinder n R))
    (boundary : ℝ → E) (hboundary : Tendsto boundary (𝓝[>] 0) (𝓝 0))
    (hGreen : ∀ r ∈ Ioo (0 : ℝ) R,
      (∫ p in lowModeTruncatedCylinder n R r, left p) =
        (∫ p in lowModeTruncatedCylinder n R r, right p) + boundary r) :
    (∫ p in cylinder n R, left p) = ∫ p in cylinder n R, right p := by
  let r (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hanti : Antitone r := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hij) 1)
  have hpos (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hpos⟩
  let A (i : ℕ) : E := ∫ p in lowModeTruncatedCylinder n R (r i), left p
  let B (i : ℕ) : E := ∫ p in lowModeTruncatedCylinder n R (r i), right p
  let F (i : ℕ) : E := boundary (r i)
  have hA : Tendsto A atTop (𝓝 (∫ p in cylinder n R, left p)) :=
    tendsto_lowModeTruncatedIntegral r hanti hr left hleft
  have hB : Tendsto B atTop (𝓝 (∫ p in cylinder n R, right p)) :=
    tendsto_lowModeTruncatedIntegral r hanti hr right hright
  have hF : Tendsto F atTop (𝓝 0) := hboundary.comp hr'
  have hcongr : (fun i => B i + F i) =ᶠ[atTop] A := by
    filter_upwards [hr.eventually (Iio_mem_nhds hR)] with i hi
    exact (hGreen (r i) ⟨hpos i, hi⟩).symm
  have hlimit : Tendsto (fun i => B i + F i) atTop (𝓝 (∫ p in cylinder n R, right p)) := by
    rw [← add_zero (∫ p in cylinder n R, right p)]
    exact hB.add hF
  exact tendsto_nhds_unique hA (hlimit.congr' hcongr)

/-- Pass a Green identity on positive-radius truncations to the full cylinder.
The lower face disappears by the annular value and derivative estimates. -/
theorem lowMode_weakIntegral_eq_of_truncatedGreen [CompleteSpace E]
    {m b : ℕ} (hbm : b < m) {R : ℝ} (hR : 0 < R)
    (u : Point n → E) (φ : TestFunction (doubledCylinder n R) ℝ ⊤)
    {U D : ℝ}
    (hu : ∀ p ∈ cylinder n R, ‖u p‖ ≤ U)
    (hd : ∀ p ∈ cylinder n R, p.1 ^ b * ‖dirDeriv (radialDir n) u p‖ ≤ D)
    (left right : Point n → E)
    (hleft : IntegrableOn left (cylinder n R)) (hright : IntegrableOn right (cylinder n R))
    (hGreen : ∀ r ∈ Ioo (0 : ℝ) R,
      (∫ p in cylinder n R ∩ {p : Point n | r < p.1}, left p) =
        (∫ p in cylinder n R ∩ {p : Point n | r < p.1}, right p) +
          lowModeSpineBoundary m R u (fun p => φ p) r) :
    (∫ p in cylinder n R, left p) = ∫ p in cylinder n R, right p :=
  lowMode_weakIntegral_eq_of_truncations hR left right hleft hright _
    (tendsto_lowModeSpineBoundary_zero hbm hR u φ hu hd) hGreen

end

end Schauder.Analyticity
