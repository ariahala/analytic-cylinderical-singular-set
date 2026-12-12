import Schauder.PDE.Heat.Representation.WeakDivergenceHeatDifferentiation
import Schauder.PDE.Heat.Representation.WeakPoissonPositiveTimeRepresentation
import Schauder.PDE.Heat.Kernel.GaussianDerivatives
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff RealInnerProductSpace Topology

private theorem continuousOn_heatKernel_fderiv_convolution
    {N M : ℕ} {A : Vec N → Vec M} (hA : Integrable A) (hcA : HasCompactSupport A)
    (x v : Vec N) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun s : ℝ => ∫ y, fderiv ℝ (heatKernel s) (x - y) v • A y)
      (Icc a b) := by
  let c (s : ℝ) := ((Real.sqrt s ^ N) * (∫ z : Vec N, heatGaussian z))⁻¹
  let P (p : ℝ × Vec N) :=
    c p.1 * (Real.exp (-⟪x - p.2, x - p.2⟫ * (4 * p.1)⁻¹) *
      (-(2 * ⟪x - p.2, v⟫) * (4 * p.1)⁻¹))
  have hformula (s : ℝ) (hs : 0 < s) (y : Vec N) :
      fderiv ℝ (heatKernel s) (x - y) v = P (s, y) := by
    have hprofile : heatKernel s = fun z : Vec N =>
        c s * Real.exp (-⟪z, z⟫ * (4 * s)⁻¹) := by
      funext z
      simp only [heatKernel, heatGaussian_inv_sqrt_smul hs, c,
        ← real_inner_self_eq_norm_sq, div_eq_mul_inv]
    have hn : HasFDerivAt (fun z : Vec N => ⟪z, z⟫)
        (2 • innerSL ℝ (x - y)) (x - y) := by
      simpa only [real_inner_self_eq_norm_sq, two_smul, two_nsmul] using
        (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt
    have hd := ((hn.neg.mul_const ((4 * s)⁻¹)).exp).const_mul (c s)
    change HasFDerivAt (fun z : Vec N => c s * Real.exp (-⟪z, z⟫ * (4 * s)⁻¹))
      _ (x - y) at hd
    have hi : innerSL ℝ (x - y) v = ⟪x - y, v⟫ := rfl
    rw [hprofile, hd.fderiv]
    simp only [P, smul_apply, neg_apply, smul_eq_mul, two_smul,
      add_apply, Pi.neg_apply, hi]
    ring
  have hP (p : ℝ × Vec N) (hp : 0 < p.1) : ContinuousAt P p := by
    have hs : ContinuousAt (fun q : ℝ × Vec N => q.1) p :=
      continuous_fst.continuousAt
    have hc : ContinuousAt c p.1 := by
      by_cases hzero : (∫ z : Vec N, heatGaussian z) = 0
      · simpa only [c, hzero, mul_zero, inv_zero] using
          (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) p.1)
      · have hden : ContinuousAt
            (fun s : ℝ => (Real.sqrt s ^ N) * (∫ z : Vec N, heatGaussian z)) p.1 :=
          (Real.continuous_sqrt.continuousAt.pow N).mul continuousAt_const
        have hden_ne : (Real.sqrt p.1 ^ N) * (∫ z : Vec N, heatGaussian z) ≠ 0 :=
          mul_ne_zero (pow_ne_zero N (Real.sqrt_pos.2 hp).ne') hzero
        exact hden.inv₀ hden_ne
    have hfour : ContinuousAt (fun q : ℝ × Vec N => 4 * q.1) p :=
      continuousAt_const.mul hs
    have hi : ContinuousAt (fun q : ℝ × Vec N => (4 * q.1)⁻¹) p :=
      hfour.inv₀ (mul_ne_zero (by norm_num) hp.ne')
    have hsq : ContinuousAt (fun q : ℝ × Vec N => ⟪x - q.2, x - q.2⟫) p := by
      fun_prop
    have hv : ContinuousAt (fun q : ℝ × Vec N => ⟪x - q.2, v⟫) p := by
      fun_prop
    have hexp : ContinuousAt
        (fun q : ℝ × Vec N => Real.exp (-⟪x - q.2, x - q.2⟫ * (4 * q.1)⁻¹)) p :=
      Real.continuous_exp.continuousAt.comp (hsq.neg.mul hi)
    have hlinear : ContinuousAt (fun q : ℝ × Vec N => 2 * ⟪x - q.2, v⟫) p :=
      continuousAt_const.mul hv
    exact (hc.comp hs).mul (hexp.mul (hlinear.neg.mul hi))

  let J := Icc (a / 2) (b + 1)
  have hJpos {s : ℝ} (hs : s ∈ J) : 0 < s :=
    (show 0 < a / 2 by positivity).trans_le hs.1
  have hcompact : IsCompact (J ×ˢ tsupport A) := isCompact_Icc.prod hcA
  have hnorm : ContinuousOn (fun p => ‖P p‖) (J ×ˢ tsupport A) :=
    fun p hp => (hP p (hJpos hp.1)).norm.continuousWithinAt
  obtain ⟨C, hC⟩ := (hcompact.image_of_continuousOn hnorm).bddAbove
  have hbound (s : ℝ) (hs : s ∈ J) (y : Vec N) :
      ‖P (s, y) • A y‖ ≤ max C 0 * ‖A y‖ := by
    by_cases hy : y ∈ tsupport A
    · have hCy : ‖P (s, y)‖ ≤ C :=
        hC (mem_image_of_mem _ (show (s, y) ∈ J ×ˢ tsupport A from ⟨hs, hy⟩))
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hCy.trans (le_max_left _ _)) (norm_nonneg _)
    · have hz : A y = 0 := by
        by_contra hn
        exact hy (subset_closure (show y ∈ Function.support A from hn))
      simp only [hz, smul_zero, norm_zero, mul_zero, le_refl]

  intro t ht
  have htpos : 0 < t := ha.trans_le ht.1
  have hJt : ∀ᶠ s in 𝓝 t, s ∈ J :=
    mem_of_superset
      (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
      Ioo_subset_Icc_self
  have hslice (s : ℝ) (hs : 0 < s) : Continuous (fun y => P (s, y)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (hP (s, y) hs).comp (continuous_const.prodMk continuous_id).continuousAt
  let B (s : ℝ) := ∫ y, P (s, y) • A y
  have hB : ContinuousAt B t := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => max C 0 * ‖A y‖) ?_ ?_ (hA.norm.const_mul _) ?_
    · filter_upwards [hJt] with s hs
      exact (hslice s (hJpos hs)).aestronglyMeasurable.smul hA.aestronglyMeasurable
    · filter_upwards [hJt] with s hs
      exact Eventually.of_forall (hbound s hs)
    · refine Eventually.of_forall fun y => ?_
      have hy : ContinuousAt (fun s : ℝ => P (s, y)) t := by
        have hpair : Tendsto (fun s : ℝ => (s, y)) (𝓝 t) (𝓝 (t, y)) :=
          (continuous_id.prodMk continuous_const).continuousAt
        exact (hP (t, y) htpos).tendsto.comp hpair
      exact (hy.smul continuousAt_const).tendsto
  have heq (s : ℝ) (hs : 0 < s) :
      B s = ∫ y, fderiv ℝ (heatKernel s) (x - y) v • A y := by
    simp only [B, hformula s hs]
  apply ContinuousAt.continuousWithinAt
  change Tendsto (fun s : ℝ => ∫ y, fderiv ℝ (heatKernel s) (x - y) v • A y)
    (𝓝 t) (𝓝 (∫ y, fderiv ℝ (heatKernel t) (x - y) v • A y))
  rw [← heq t htpos]
  exact hB.tendsto.congr' (hJt.mono fun s hs => heq s (hJpos hs))

/-- At positive times, the change in the heat convolution of compactly supported
weak divergence data is the time integral of the source and flux convolutions. -/
theorem heatConvolution_sub_eq_intervalIntegral_of_weakDivergence
    {N M : ℕ} {U F : Vec N → Vec M} {A : Fin N → Vec N → Vec M}
    (hU : Integrable U) (hcU : HasCompactSupport U)
    (hF : Integrable F) (hcF : HasCompactSupport F)
    (hA : ∀ i, Integrable (A i)) (hcA : ∀ i, HasCompactSupport (A i))
    (hweak : ∀ φ : Vec N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
      (∫ y, (∑ i : Fin N, fderiv ℝ
        (fun z : Vec N => fderiv ℝ φ z (e i)) y (e i)) • U y) =
        (∫ y, φ y • F y) - ∑ i : Fin N, (∫ y, fderiv ℝ φ y (e i) • A i y))
    (x : Vec N) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
    (∫ y, heatKernel b (x - y) • U y) - (∫ y, heatKernel a (x - y) • U y) =
      ∫ t in a..b, (∫ y, heatKernel t (x - y) • F y) +
        ∑ i : Fin N, (∫ y, fderiv ℝ (heatKernel t) (x - y) (e i) • A i y) := by
  let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
  let H (t : ℝ) := ∫ y, heatKernel t (x - y) • U y
  let G (t : ℝ) := ∫ y, heatKernel t (x - y) • F y
  let Q (i : Fin N) (t : ℝ) := ∫ y, fderiv ℝ (heatKernel t) (x - y) (e i) • A i y
  let D (t : ℝ) := G t + ∑ i : Fin N, Q i t
  have hpos (t : ℝ) (ht : t ∈ uIcc a b) : 0 < t := by
    rw [uIcc_of_le hab] at ht
    exact ha.trans_le ht.1
  have hH (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt H (D t) t :=
    hasDerivAt_heatConvolution_of_compactSupport_weakDivergence
      hU hcU hF hcF hA hcA hweak x (hpos t ht)
  have hG : ContinuousOn G (uIcc a b) := by
    intro t ht
    exact (hasDerivAt_heatKernel_convolution_of_integrable_compactSupport
      hF hcF x (hpos t ht)).continuousAt.continuousWithinAt
  have hQ (i : Fin N) : ContinuousOn (Q i) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_heatKernel_fderiv_convolution (hA i) (hcA i) x (e i) ha
  have hD : ContinuousOn D (uIcc a b) :=
    hG.add (continuousOn_finsetSum _ fun i _ => hQ i)
  have hDint : IntervalIntegrable D volume a b := hD.intervalIntegrable
  change H b - H a = ∫ t in a..b, D t
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hH hDint).symm

end Schauder
