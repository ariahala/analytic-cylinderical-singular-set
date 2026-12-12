import Schauder.PDE.Heat.Representation.WeakDivergencePositiveTimeRepresentation
import Schauder.PDE.Heat.Representation.HeatInitialTraceRepresentative
import Schauder.PDE.Heat.Divergence.HeatDivergenceBoundedFlux
import Schauder.PDE.Heat.Convolution.HeatSourceConvolutionBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff NNReal RealInnerProductSpace Topology

private theorem continuousAt_heatReconstruction_flux
    {n m : ℕ} {A : Vec n → Vec m} (hA : Integrable A)
    (hcA : HasCompactSupport A) (x v : Vec n) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun r : ℝ => ∫ y, fderiv ℝ (heatKernel r) (x - y) v • A y) t := by
  let c (r : ℝ) := ((Real.sqrt r ^ n) * (∫ z : Vec n, heatGaussian z))⁻¹
  let P (p : ℝ × Vec n) :=
    c p.1 * (Real.exp (-⟪x - p.2, x - p.2⟫ * (4 * p.1)⁻¹) *
      (-(2 * ⟪x - p.2, v⟫) * (4 * p.1)⁻¹))
  have hformula (r : ℝ) (hr : 0 < r) (y : Vec n) :
      fderiv ℝ (heatKernel r) (x - y) v = P (r, y) := by
    have hprofile : heatKernel r = fun z : Vec n =>
        c r * Real.exp (-⟪z, z⟫ * (4 * r)⁻¹) := by
      funext z
      simp only [heatKernel, heatGaussian_inv_sqrt_smul hr, c,
        ← real_inner_self_eq_norm_sq, div_eq_mul_inv]
    have hn : HasFDerivAt (fun z : Vec n => ⟪z, z⟫)
        (2 • innerSL ℝ (x - y)) (x - y) := by
      simpa only [real_inner_self_eq_norm_sq, two_smul, two_nsmul] using
        (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt
    have hd := ((hn.neg.mul_const ((4 * r)⁻¹)).exp).const_mul (c r)
    change HasFDerivAt (fun z : Vec n => c r * Real.exp (-⟪z, z⟫ * (4 * r)⁻¹))
      _ (x - y) at hd
    have hi : innerSL ℝ (x - y) v = ⟪x - y, v⟫ := rfl
    rw [hprofile, hd.fderiv]
    simp only [P, smul_apply, neg_apply, smul_eq_mul, two_smul,
      add_apply, Pi.neg_apply, hi]
    ring
  have hP (p : ℝ × Vec n) (hp : 0 < p.1) : ContinuousAt P p := by
    have hr : ContinuousAt (fun q : ℝ × Vec n => q.1) p :=
      continuous_fst.continuousAt
    have hc : ContinuousAt c p.1 := by
      by_cases hzero : (∫ z : Vec n, heatGaussian z) = 0
      · simpa only [c, hzero, mul_zero, inv_zero] using
          (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) p.1)
      · have hden : ContinuousAt
            (fun r : ℝ => (Real.sqrt r ^ n) * (∫ z : Vec n, heatGaussian z)) p.1 :=
          (Real.continuous_sqrt.continuousAt.pow n).mul continuousAt_const
        exact hden.inv₀ (mul_ne_zero (pow_ne_zero n (Real.sqrt_pos.2 hp).ne') hzero)
    have hfour : ContinuousAt (fun q : ℝ × Vec n => 4 * q.1) p :=
      continuousAt_const.mul hr
    have hi : ContinuousAt (fun q : ℝ × Vec n => (4 * q.1)⁻¹) p :=
      hfour.inv₀ (mul_ne_zero (by norm_num) hp.ne')
    have hsq : ContinuousAt (fun q : ℝ × Vec n => ⟪x - q.2, x - q.2⟫) p := by
      fun_prop
    have hv : ContinuousAt (fun q : ℝ × Vec n => ⟪x - q.2, v⟫) p := by
      fun_prop
    have hexp : ContinuousAt
        (fun q : ℝ × Vec n => Real.exp (-⟪x - q.2, x - q.2⟫ * (4 * q.1)⁻¹)) p :=
      Real.continuous_exp.continuousAt.comp (hsq.neg.mul hi)
    have hlinear : ContinuousAt (fun q : ℝ × Vec n => 2 * ⟪x - q.2, v⟫) p :=
      continuousAt_const.mul hv
    exact (hc.comp hr).mul (hexp.mul (hlinear.neg.mul hi))
  let J := Icc (t / 2) (t + 1)
  have hJpos {r : ℝ} (hr : r ∈ J) : 0 < r :=
    (show 0 < t / 2 by positivity).trans_le hr.1
  have hJt : ∀ᶠ r in 𝓝 t, r ∈ J :=
    mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Icc_self
  have hcompact : IsCompact (J ×ˢ tsupport A) := isCompact_Icc.prod hcA
  have hnorm : ContinuousOn (fun p => ‖P p‖) (J ×ˢ tsupport A) :=
    fun p hp => (hP p (hJpos hp.1)).norm.continuousWithinAt
  obtain ⟨C, hC⟩ := (hcompact.image_of_continuousOn hnorm).bddAbove
  have hbound (r : ℝ) (hr : r ∈ J) (y : Vec n) :
      ‖P (r, y) • A y‖ ≤ max C 0 * ‖A y‖ := by
    by_cases hy : y ∈ tsupport A
    · have hCy : ‖P (r, y)‖ ≤ C :=
        hC (mem_image_of_mem _ (show (r, y) ∈ J ×ˢ tsupport A from ⟨hr, hy⟩))
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hCy.trans (le_max_left _ _)) (norm_nonneg _)
    · have hz : A y = 0 := by
        by_contra hn
        exact hy (subset_closure (show y ∈ Function.support A from hn))
      simp only [hz, smul_zero, norm_zero, mul_zero, le_refl]
  let B (r : ℝ) := ∫ y, P (r, y) • A y
  have hB : ContinuousAt B t := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => max C 0 * ‖A y‖) ?_ ?_ (hA.norm.const_mul _) ?_
    · filter_upwards [hJt] with r hr
      have hslice : Continuous (fun y => P (r, y)) := by
        refine continuous_iff_continuousAt.mpr fun y => ?_
        exact (hP (r, y) (hJpos hr)).comp
          (continuous_const.prodMk continuous_id).continuousAt
      exact hslice.aestronglyMeasurable.smul hA.aestronglyMeasurable
    · filter_upwards [hJt] with r hr
      exact Eventually.of_forall (hbound r hr)
    · refine Eventually.of_forall fun y => ?_
      have hy : ContinuousAt (fun r : ℝ => P (r, y)) t := by
        have hpair : Tendsto (fun r : ℝ => (r, y)) (𝓝 t) (𝓝 (t, y)) :=
          (continuous_id.prodMk continuous_const).continuousAt
        exact (hP (t, y) ht).tendsto.comp hpair
      exact (hy.smul continuousAt_const).tendsto
  have heq (r : ℝ) (hr : 0 < r) :
      B r = ∫ y, fderiv ℝ (heatKernel r) (x - y) v • A y := by
    simp only [B, hformula r hr]
  change Tendsto (fun r : ℝ => ∫ y, fderiv ℝ (heatKernel r) (x - y) v • A y)
    (𝓝 t) (𝓝 (∫ y, fderiv ℝ (heatKernel t) (x - y) v • A y))
  rw [← heq t ht]
  exact hB.tendsto.congr' (hJt.mono fun r hr => heq r (hJpos hr))

private theorem integrable_heatReconstruction_gradient {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Integrable (fun z : Vec n => ‖fderiv ℝ (heatKernel r) z‖) := by
  let b : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Vec 1 := EuclideanSpace.single (0 : Fin 1) 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hb (i : Fin n) : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  -- Constant coordinate fluxes give integrability of the directional derivatives.
  have hdir (j : Fin n) :
      Integrable (fun z : Vec n => ‖fderiv ℝ (heatKernel r) z (b j)‖) := by
    let A (i : Fin n) (_ : Vec n) : Vec 1 := if i = j then v else 0
    have hA (i : Fin n) : Continuous (A i) := continuous_const
    have hAB (i : Fin n) (z : Vec n) : ‖A i z‖ ≤ (1 : ℝ) := by
      by_cases hij : i = j <;> simp [A, hij, hv]
    have hi := (norm_heatKernel_divergence_convolution_le_bounded_flux hr (0 : Vec n)
      b (fun i => (hb i).le) A hA (fun _ => 1) (fun _ => zero_le_one) hAB).1.norm
    have heq (z : Vec n) :
        (∑ i : Fin n, fderiv ℝ (heatKernel r) z (b i) • A i (0 - z)) =
          fderiv ℝ (heatKernel r) z (b j) • v := by
      rw [Finset.sum_eq_single j]
      · simp only [A, if_pos rfl]
      · intro i _ hij
        simp only [A, if_neg hij, smul_zero]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    simpa only [heq, norm_smul, hv, mul_one] using hi
  have hcont : Continuous (fun z : Vec n => fderiv ℝ (heatKernel r) z) := by
    have hK : ContDiff ℝ 1 (heatKernel (N := n) r) := by
      let A : Vec n →L[ℝ] Vec n := (Real.sqrt r)⁻¹ • ContinuousLinearMap.id ℝ (Vec n)
      let c : ℝ := ((Real.sqrt r ^ n) * (∫ z : Vec n, heatGaussian z))⁻¹
      have hsq : ContDiff ℝ 1 (fun z : Vec n => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
      have hsqA : ContDiff ℝ 1 (fun z : Vec n => ‖A z‖ ^ 2) :=
        hsq.comp A.contDiff
      change ContDiff ℝ 1 (fun z : Vec n => c * Real.exp (-(‖A z‖ ^ 2) / 4))
      exact contDiff_const.mul (Real.contDiff_exp.comp (hsqA.neg.div_const 4))
    exact hK.continuous_fderiv one_ne_zero
  refine (integrable_finsetSum Finset.univ fun i _ => hdir i).mono'
    hcont.norm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  let L := fderiv ℝ (heatKernel r) z
  change ‖L‖ ≤ ∑ i : Fin n, ‖L (b i)‖
  refine ContinuousLinearMap.opNorm_le_bound L
    (Finset.sum_nonneg fun i _ => norm_nonneg _) fun u => ?_
  calc
    ‖L u‖ = ‖∑ i : Fin n, L (b.toBasis.repr u i • b.toBasis i)‖ := by
      rw [← _root_.map_sum, b.toBasis.sum_repr]
    _ ≤ ∑ i : Fin n, ‖L (b.toBasis.repr u i • b.toBasis i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ‖u‖ * ‖L (b i)‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hcoord : ‖b.toBasis.repr u i‖ ≤ ‖u‖ := by
        change ‖b.repr u i‖ ≤ ‖u‖
        rw [b.repr_apply_apply]
        simpa only [hb i, one_mul] using (norm_inner_le_norm (𝕜 := ℝ) (b i) u)
      change ‖L (b.toBasis.repr u i • b i)‖ ≤ _
      rw [map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
    _ = (∑ i : Fin n, ‖L (b i)‖) * ‖u‖ := by rw [← Finset.mul_sum, mul_comm]

private theorem tendsto_heatReconstruction_tail {m : ℕ} {K : ℝ → Vec m} {P : ℝ → ℝ}
    (hK : ContinuousOn K (Ioi 0)) (hP : IntervalIntegrable P volume 0 1)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, ‖K r‖ ≤ P r) :
    Tendsto (fun a : ℝ => ∫ r in a..1, K r) (𝓝[Ioi (0 : ℝ)] 0)
      (𝓝 (∫ r in 0..1, K r)) := by
  have hstrip : ContinuousOn K (Ioc (0 : ℝ) 1) := hK.mono fun _ hr => hr.1
  have hm : AEStronglyMeasurable K (volume.restrict (Ioc (0 : ℝ) 1)) := by
    first
    | exact hstrip.aestronglyMeasurable measurableSet_Ioc
    | exact (hstrip.measurableOn measurableSet_Ioc).aestronglyMeasurable
  have hi : IntegrableOn K (Ioc (0 : ℝ) 1) :=
    hP.1.mono' hm ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hbound))
  let K₀ := (Ioc (0 : ℝ) 1).indicator K
  have hi₀ : Integrable K₀ := (integrable_indicator_iff measurableSet_Ioc).2 hi
  have hc : Continuous (fun a : ℝ => ∫ r in 0..a, K₀ r) :=
    intervalIntegral.continuous_primitive (fun a b => hi₀.intervalIntegrable) 0
  have hlim : Tendsto (fun a : ℝ => (∫ r in 0..1, K r) - ∫ r in 0..a, K₀ r)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (∫ r in 0..1, K r)) := by
    have hc₀ := hc.continuousAt (x := (0 : ℝ))
    simpa only [intervalIntegral.integral_same, sub_zero] using
      (tendsto_const_nhds.sub (hc₀.tendsto.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun a : ℝ => (∫ r in 0..1, K r) - ∫ r in 0..a, K₀ r)
          (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ((∫ r in 0..1, K r) - ∫ r in 0..0, K₀ r)))
  refine hlim.congr' ?_
  have hlt : ∀ᶠ a : ℝ in 𝓝[Ioi (0 : ℝ)] 0, a < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hlt] with a ha ha₁
  have ha₀ : 0 < a := ha
  have hia : IntervalIntegrable K volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₀.le).2
      (hi.mono_set fun _ hr => ⟨hr.1, hr.2.trans ha₁.le⟩)
  have hib : IntervalIntegrable K volume a 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₁.le).2
      (hi.mono_set fun _ hr => ⟨ha₀.trans hr.1, hr.2⟩)
  have heq : (∫ r in 0..a, K₀ r) = ∫ r in 0..a, K r := by
    rw [intervalIntegral.integral_of_le ha₀.le, intervalIntegral.integral_of_le ha₀.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr =>
      indicator_of_mem (show r ∈ Ioc (0 : ℝ) 1 from ⟨hr.1, hr.2.trans ha₁.le⟩) K
  rw [heq, ← intervalIntegral.integral_add_adjacent_intervals hia hib]
  abel

private theorem integral_heatReconstruction_sq {m : ℕ} {K : ℝ → Vec m}
    (hK : ContinuousOn K (Ioi 0)) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    (∫ s in a..1, (2 * s) • K (s ^ 2)) = ∫ r in a ^ 2..1, K r := by
  have ha₂ : a ^ 2 ≤ 1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha₁)]
  have hsq : ContinuousOn (fun s : ℝ => s ^ 2) (uIcc a 1) :=
    (continuous_id.pow 2).continuousOn
  have hmap : MapsTo (fun s : ℝ => s ^ 2) (uIcc a 1) (Ioi 0) := by
    rw [uIcc_of_le ha₁]
    intro s hs
    have hs₀ : 0 < s := ha.trans_le hs.1
    exact pow_pos hs₀ 2
  have hL : IntervalIntegrable (fun s : ℝ => (2 * s) • K (s ^ 2)) volume a 1 :=
    ((continuous_const.mul continuous_id).continuousOn.smul (hK.comp hsq hmap)).intervalIntegrable
  have hR : IntervalIntegrable K volume (a ^ 2) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha₂]
    exact hK.mono fun _ hr => (pow_pos ha 2).trans_le hr.1
  let b : OrthonormalBasis (Fin m) ℝ (Vec m) := EuclideanSpace.basisFun (Fin m) ℝ
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply, b.repr_apply_apply]
  let L : Vec m →L[ℝ] ℝ := innerSL ℝ (b i)
  change L (∫ s in a..1, (2 * s) • K (s ^ 2)) = L (∫ r in a ^ 2..1, K r)
  have hcomm {f : ℝ → Vec m} {u : ℝ} (hu : u ≤ 1)
      (hf : IntervalIntegrable f volume u 1) :
      L (∫ r in u..1, f r) = ∫ r in u..1, L (f r) := by
    rw [intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hu]
    first
    | exact L.integral_comp_comm hf.1
    | exact (L.integral_comp_comm hf.1).symm
  rw [hcomm ha₁ hL, hcomm ha₂ hR]
  have hderiv (s : ℝ) :
      HasDerivWithinAt (fun s : ℝ => s ^ 2) (2 * s) (Ioi s) s := by
    apply HasDerivAt.hasDerivWithinAt
    simpa using hasDerivAt_pow 2 s
  have hg : ContinuousOn (fun r => L (K r))
      ((fun s : ℝ => s ^ 2) '' uIcc a 1) := by
    refine (L.continuous.comp_continuousOn hK).mono ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hmap hs
  have hsubst := intervalIntegral.integral_comp_mul_deriv'' hsq
    (fun s _ => hderiv s) ((continuous_const.mul continuous_id).continuousOn) hg
  simpa only [Function.comp_apply, one_pow, map_smul, smul_eq_mul, mul_comm] using hsubst

open intervalIntegral Real in
/-- The unit-time heat terms reconstruct the compactly supported weak solution
almost everywhere; no pointwise values of the weak solution are prescribed. -/
theorem ae_eq_weakDivergence_unitTime_heat_reconstruction
    {n m : ℕ} {w g : Vec n → Vec m} {F : Fin n → Vec n → Vec m}
    (hw : Integrable w) (hcw : HasCompactSupport w)
    (hg : Integrable g) (hcg : HasCompactSupport g)
    (hF : ∀ i, Integrable (F i)) (hcF : ∀ i, HasCompactSupport (F i))
    (hweak : ∀ φ : Vec n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
      (∫ y, (∑ i : Fin n, fderiv ℝ
        (fun z : Vec n => fderiv ℝ φ z (e i)) y (e i)) • w y) =
        (∫ y, φ y • g y) - ∑ i : Fin n, (∫ y, fderiv ℝ φ y (e i) • F i y))
    {Bw Bg : ℝ≥0} {BF : Fin n → ℝ≥0}
    (hBw : ∀ᵐ y ∂(volume : Measure (Vec n)), ‖w y‖ ≤ (Bw : ℝ))
    (hBg : ∀ᵐ y ∂(volume : Measure (Vec n)), ‖g y‖ ≤ (Bg : ℝ))
    (hBF : ∀ i y, ‖F i y‖ ≤ (BF i : ℝ)) :
    let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
    (fun x : Vec n =>
      (∫ y, heatKernel 1 (x - y) • w y) -
        (∫ s in (0 : ℝ)..1, (2 * s) •
          (∑ i : Fin n, ∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) (e i) • F i y)) -
        (∫ s in (0 : ℝ)..1, (2 * s) • (∫ y, heatKernel (s ^ 2) (x - y) • g y)))
      =ᵐ[(volume : Measure (Vec n))] w := by
  apply ae_eq_of_tendsto_heatConvolution hw hBw
  intro x
  let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
  let H (r : ℝ) := ∫ y, heatKernel r (x - y) • w y
  let D (r : ℝ) := ∑ i : Fin n, ∫ y, fderiv ℝ (heatKernel r) (x - y) (e i) • F i y
  let S (r : ℝ) := ∫ y, heatKernel r (x - y) • g y
  let Q (K : ℝ → Vec m) (s : ℝ) := (2 * s) • K (s ^ 2)
  let C := (∫ z : Vec n, ‖fderiv ℝ (heatKernel 1) z‖) * ∑ i : Fin n, (BF i : ℝ)
  have hDc : ContinuousOn D (Ioi 0) :=
    continuousOn_finsetSum _ fun i _ r hr =>
      (continuousAt_heatReconstruction_flux (hF i) (hcF i) x (e i) hr).continuousWithinAt
  have hSc : ContinuousOn S (Ioi 0) := fun r hr =>
    (hasDerivAt_heatKernel_convolution_of_integrable_compactSupport
      hg hcg x hr).continuousAt.continuousWithinAt
  have hD (r : ℝ) (hr : 0 < r) : ‖D r‖ ≤ (Real.sqrt r)⁻¹ * C := by
    have hb (i : Fin n) : ‖e i‖ = 1 := e.orthonormal.norm_eq_one i
    have hi (i : Fin n) :
        ‖∫ y, fderiv ℝ (heatKernel r) (x - y) (e i) • F i y‖ ≤
          (∫ z : Vec n, ‖fderiv ℝ (heatKernel r) z‖) * (BF i : ℝ) := by
      have hk : Integrable (fun y : Vec n => ‖fderiv ℝ (heatKernel r) (x - y)‖) :=
        (integrable_heatReconstruction_gradient hr).comp_sub_left x
      calc
        _ ≤ ∫ y : Vec n, ‖fderiv ℝ (heatKernel r) (x - y)‖ * (BF i : ℝ) :=
          norm_integral_le_of_norm_le (hk.mul_const _) (ae_of_all _ fun y => by
            rw [norm_smul]
            have hop : ‖fderiv ℝ (heatKernel r) (x - y) (e i)‖ ≤
                ‖fderiv ℝ (heatKernel r) (x - y)‖ := by
              simpa only [hb i, mul_one] using
                (ContinuousLinearMap.le_opNorm (fderiv ℝ (heatKernel r) (x - y)) (e i))
            exact (mul_le_mul_of_nonneg_left (hBF i y) (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_right hop (BF i).coe_nonneg))
        _ = _ := by
          rw [MeasureTheory.integral_mul_const]
          exact congrArg (fun q : ℝ => q * (BF i : ℝ))
            (integral_sub_left_eq_self
              (fun z : Vec n => ‖fderiv ℝ (heatKernel r) z‖)
              (volume : Measure (Vec n)) x)
    have hscale :
        (∫ z : Vec n, ‖fderiv ℝ (heatKernel r) z‖) =
          (Real.sqrt r)⁻¹ * (∫ z : Vec n, ‖fderiv ℝ (heatKernel 1) z‖) := by
      simpa only [Real.rpow_zero, mul_one, zero_sub, neg_div, Real.rpow_neg hr.le,
        ← Real.sqrt_eq_rpow] using
        integral_norm_heatKernel_gradient_mul_rpow_eq_scaled_unit (N := n) hr 0 le_rfl
    calc
      ‖D r‖ ≤ ∑ i : Fin n, ‖∫ y, fderiv ℝ (heatKernel r) (x - y) (e i) • F i y‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i : Fin n, (∫ z : Vec n, ‖fderiv ℝ (heatKernel r) z‖) * (BF i : ℝ) :=
        Finset.sum_le_sum fun i _ => hi i
      _ = _ := by rw [← Finset.mul_sum, hscale, mul_assoc]
  have hS (r : ℝ) (hr : 0 < r) : ‖S r‖ ≤ (Bg : ℝ) := by
    let G (y : Vec n) := if ‖g y‖ ≤ (Bg : ℝ) then g y else 0
    have hG (y : Vec n) : ‖G y‖ ≤ (Bg : ℝ) := by
      by_cases hy : ‖g y‖ ≤ (Bg : ℝ)
      · simpa only [G, if_pos hy] using hy
      · simpa only [G, if_neg hy, norm_zero] using Bg.coe_nonneg
    have heq : S r = ∫ y, heatKernel r (x - y) • G y := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hBg] with y hy
      simp only [G, if_pos hy]
    rw [heq]
    have hcenter : (∫ y, heatKernel r (x - y) • G y) =
        ∫ z : Vec n, heatKernel r z • G (x - z) := by
      simpa only [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun z : Vec n => heatKernel r z • G (x - z))
          (volume : Measure (Vec n)) x)
    rw [hcenter]
    exact norm_heatKernel_source_convolution_le_sup hG hr x
  have hTD := tendsto_heatReconstruction_tail hDc
    ((intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := -(1 / 2 : ℝ)) (by norm_num)).mul_const C) (fun r hr => by
        simpa only [Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow] using hD r hr.1)
  have hTS := tendsto_heatReconstruction_tail hSc
    (continuous_const.intervalIntegrable 0 1) (fun r hr => hS r hr.1)
  have hQc (K : ℝ → Vec m) (hK : ContinuousOn K (Ioi 0)) :
      ContinuousOn (Q K) (Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn.smul
      (hK.comp (continuous_id.pow 2).continuousOn (by
        intro s hs
        change 0 < s ^ 2
        exact pow_pos (show 0 < s from hs) 2))
  have hQD := tendsto_heatReconstruction_tail (hQc D hDc)
    (continuous_const.intervalIntegrable 0 1) (fun s hs => by
      have hs₀ : 0 < s := hs.1
      change ‖(2 * s) • D (s ^ 2)‖ ≤ 2 * C
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * s)]
      calc
        (2 * s) * ‖D (s ^ 2)‖ ≤ (2 * s) * ((Real.sqrt (s ^ 2))⁻¹ * C) :=
          mul_le_mul_of_nonneg_left (hD _ (pow_pos hs₀ 2)) (by positivity)
        _ = 2 * C := by
          rw [Real.sqrt_sq_eq_abs, abs_of_pos hs₀, mul_assoc, ← mul_assoc s,
            mul_inv_cancel₀ hs₀.ne', one_mul])
  have hQS := tendsto_heatReconstruction_tail (hQc S hSc)
    (((continuous_const.mul continuous_id).mul continuous_const :
        Continuous (fun s : ℝ => (2 * s) * (Bg : ℝ))).intervalIntegrable 0 1)
    (fun s hs => by
      have hs₀ : 0 < s := hs.1
      change ‖(2 * s) • S (s ^ 2)‖ ≤ (2 * s) * (Bg : ℝ)
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * s)]
      exact mul_le_mul_of_nonneg_left (hS _ (pow_pos hs₀ 2)) (by positivity))
  have hlt : ∀ᶠ a : ℝ in 𝓝[Ioi (0 : ℝ)] 0, a < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hsmall : ∀ᶠ a : ℝ in 𝓝[Ioi (0 : ℝ)] 0, a ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, hlt] with a ha hb using ⟨ha, hb⟩
  have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[Ioi (0 : ℝ)] 0) (𝓝[Ioi (0 : ℝ)] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun s : ℝ => s ^ 2) := by fun_prop
      have hzero : Tendsto (fun s : ℝ => s ^ 2) (𝓝[Ioi (0 : ℝ)] 0)
          (𝓝 ((0 : ℝ) ^ 2)) := hc.continuousAt.continuousWithinAt
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hzero
    · exact hsmall.mono fun s hs => pow_pos hs.1 2
  have hsub (K : ℝ → Vec m) (hK : ContinuousOn K (Ioi 0)) :
      (fun s : ℝ => ∫ r in s ^ 2..1, K r) =ᶠ[𝓝[Ioi (0 : ℝ)] 0]
        (fun s : ℝ => ∫ r in s..1, Q K r) :=
    hsmall.mono fun _ hs => (integral_heatReconstruction_sq hK hs.1 hs.2.le).symm
  have hD₀ : (∫ r in 0..1, D r) = ∫ s in 0..1, Q D s :=
    tendsto_nhds_unique (((hTD.comp hsq).congr' (hsub D hDc))) hQD
  have hS₀ : (∫ r in 0..1, S r) = ∫ s in 0..1, Q S s :=
    tendsto_nhds_unique (((hTS.comp hsq).congr' (hsub S hSc))) hQS
  change Tendsto H (𝓝[Ioi (0 : ℝ)] 0)
    (𝓝 (H 1 - (∫ s in 0..1, Q D s) - ∫ s in 0..1, Q S s))
  rw [← hD₀, ← hS₀]
  refine ((tendsto_const_nhds.sub hTD).sub hTS).congr' ?_
  filter_upwards [hsmall] with a ha
  have hrep : H 1 - H a = ∫ r in a..1, S r + D r :=
    heatConvolution_sub_eq_intervalIntegral_of_weakDivergence
      hw hcw hg hcg hF hcF hweak x ha.1 ha.2.le
  have hpos : uIcc a 1 ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le ha.2.le]
    exact fun _ hr => ha.1.trans_le hr.1
  rw [intervalIntegral.integral_add (hSc.mono hpos).intervalIntegrable
    (hDc.mono hpos).intervalIntegrable] at hrep
  rw [sub_sub, add_comm, ← hrep]
  abel

end Schauder
