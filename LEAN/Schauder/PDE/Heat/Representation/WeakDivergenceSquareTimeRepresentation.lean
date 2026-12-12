import Schauder.PDE.Heat.Representation.WeakDivergenceHeatDifferentiation
import Schauder.PDE.Heat.Divergence.HeatDivergenceBoundedFlux
import Schauder.PDE.Heat.Representation.HeatConvolutionContinuousPointTrace
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

/-- Square-time heat representation for compactly supported data with
`Δu = div A`. The square-time integrand is set to zero at the initial endpoint. -/
theorem heatConvolution_sq_sub_value_eq_integral_of_weakDivergence
    {N M : ℕ} {u : Vec N → Vec M} {A : Fin N → Vec N → Vec M}
    (hu : Integrable u) (hcu : HasCompactSupport u)
    (hAu : ∀ i, Integrable (A i)) (hcA : ∀ i, HasCompactSupport (A i))
    (hweak : ∀ φ : Vec N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
      (∫ y, (∑ i : Fin N, fderiv ℝ
        (fun z : Vec N => fderiv ℝ φ z (e i)) y (e i)) • u y) =
        -∑ i : Fin N, (∫ y, fderiv ℝ φ y (e i) • A i y))
    (hA : ∀ i, Continuous (A i)) (B : Fin N → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hAB : ∀ i z, ‖A i z‖ ≤ B i)
    (hum : Measurable u) {L : ℝ} (huL : ∀ y, ‖u y‖ ≤ L)
    (x : Vec N) (hux : ContinuousAt u x) {a : ℝ} (ha : 0 < a) :
    let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
    let H (t : ℝ) := ∫ y, heatKernel t (x - y) • u y
    let D (t : ℝ) := ∑ i : Fin N, (∫ y, fderiv ℝ (heatKernel t) (x - y) (e i) • A i y)
    H (a ^ 2) - u x = ∫ s in 0..a, if s = 0 then 0 else (2 * s) • D (s ^ 2) := by
  classical
  let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
  let H (t : ℝ) := ∫ y, heatKernel t (x - y) • u y
  let D (t : ℝ) := ∑ i : Fin N, (∫ y, fderiv ℝ (heatKernel t) (x - y) (e i) • A i y)
  let P (s : ℝ) := if s = 0 then u x else H (s ^ 2)
  let G (s : ℝ) := if s = 0 then 0 else (2 * s) • D (s ^ 2)
  change H (a ^ 2) - u x = ∫ s in 0..a, G s

  have hcF : HasCompactSupport (0 : Vec N → Vec M) := by
    change IsCompact (closure (Function.support (0 : Vec N → Vec M)))
    rw [Function.support_zero, closure_empty]
    exact isCompact_empty
  have hH {t : ℝ} (ht : 0 < t) : HasDerivAt H (D t) t := by
    have h := hasDerivAt_heatConvolution_of_compactSupport_weakDivergence
      (F := (0 : Vec N → Vec M)) hu hcu (by simp) hcF hAu hcA
      (fun φ hφ hcφ => by
        simpa only [Pi.zero_apply, smul_zero, integral_zero, zero_sub] using hweak φ hφ hcφ)
      x ht
    simpa only [H, D, e, Pi.zero_apply, smul_zero, integral_zero, zero_add] using h

  have hzero : ContinuousAt P 0 := by
    have htrace : Tendsto H (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (u x)) :=
      tendsto_heatKernel_convolution_at_continuous_point hum x huL hux
    have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 (0 : ℝ)) := by
      have hc : Continuous (fun s : ℝ => s ^ 2) := continuous_id.pow 2
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto
    change Tendsto P (𝓝 0) (𝓝 (P 0))
    rw [show P 0 = u x by simp only [P, ite_eq_left rfl]]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ioi (0 : ℝ) → dist (H t) (u x) < ε :=
      eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.1 htrace ε hε)
    filter_upwards [hsq.eventually hnear] with s hs
    by_cases hz : s = 0
    · subst s
      simpa only [P, ite_eq_left rfl, dist_self] using hε
    · simpa only [P, ite_eq_right hz] using hs (sq_pos_of_ne_zero hz)

  have hderiv (s : ℝ) (hs : 0 < s) : HasDerivAt P (G s) s := by
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    have houter : HasDerivAt H (D (s ^ 2)) (s ^ 2) :=
      hH (pow_pos hs 2)
    have hd : HasDerivAt (fun r : ℝ => H (r ^ 2)) ((2 * s) • D (s ^ 2)) s := by
      change HasDerivAt (H ∘ fun r : ℝ => r ^ 2) ((2 * s) • D (s ^ 2)) s
      exact houter.scomp s hsq
    rw [show G s = (2 * s) • D (s ^ 2) by simp only [G, ite_eq_right hs.ne']]
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds (show s ∈ Ioi (0 : ℝ) from hs)] with r hr
    have hr' : 0 < r := hr
    simp only [P, ite_eq_right hr'.ne']

  -- Transfer the centered flux estimate to the spatial convention of `D`.
  have he (i : Fin N) : ‖e i‖ ≤ 1 := (e.orthonormal.norm_eq_one i).le
  have hcenter {t : ℝ} (ht : 0 < t) :
      D t = ∫ y : Vec N, ∑ i : Fin N, fderiv ℝ (heatKernel t) y (e i) • A i (x - y) := by
    let f (i : Fin N) (y : Vec N) := fderiv ℝ (heatKernel t) y (e i) • A i (x - y)
    have hf (i : Fin N) : Integrable (f i) := by
      let ei (j : Fin N) : Vec N := if j = i then e j else 0
      have hei (j : Fin N) : ‖ei j‖ ≤ 1 := by
        by_cases hj : j = i
        · simpa only [ei, ite_eq_left hj] using he j
        · simp only [ei, ite_eq_right hj, norm_zero, zero_le_one]
      have hi := (norm_heatKernel_divergence_convolution_le_bounded_flux
        ht x ei hei A hA B hB hAB).1
      have hsingle : (fun y : Vec N => ∑ j : Fin N,
          fderiv ℝ (heatKernel t) y (ei j) • A j (x - y)) = f i := by
        funext y
        rw [Finset.sum_eq_single i]
        · simp only [ei, ite_eq_left rfl, f]
        · intro j _ hj
          simp only [ei, ite_eq_right hj, map_zero, zero_smul]
        · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
      rwa [hsingle] at hi
    change D t = ∫ y, ∑ i : Fin N, f i y
    rw [integral_finsetSum _ (fun i _ => hf i)]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [f, sub_sub_cancel] using
      (integral_sub_left_eq_self (f i) (volume : Measure (Vec N)) x)

  let C : ℝ := (∫ y : Vec N, ‖fderiv ℝ (heatKernel 1) y‖) * ∑ i : Fin N, B i
  have hbound (s : ℝ) (hs : 0 < s) : ‖G s‖ ≤ 2 * C := by
    have ht : 0 < s ^ 2 := pow_pos hs 2
    have hb : ‖D (s ^ 2)‖ ≤ s⁻¹ * C := by
      rw [hcenter ht]
      simpa only [Real.sqrt_sq_eq_abs, abs_of_pos hs, mul_assoc, C] using
        (norm_heatKernel_divergence_convolution_le_bounded_flux ht x e he A hA B hB hAB).2
    have hs₂ : 0 ≤ 2 * s := mul_nonneg (by norm_num) hs.le
    rw [show G s = (2 * s) • D (s ^ 2) by simp only [G, ite_eq_right hs.ne'],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hs₂]
    calc
      (2 * s) * ‖D (s ^ 2)‖ ≤ (2 * s) * (s⁻¹ * C) :=
        mul_le_mul_of_nonneg_left hb hs₂
      _ = 2 * C := by
        rw [← mul_assoc (2 * s), mul_assoc 2 s, mul_inv_cancel₀ hs.ne', mul_one]

  -- On the integration interval, the integrand agrees a.e. with `deriv P`.
  have hint : IntervalIntegrable G volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    let μ := (volume : Measure ℝ).restrict (Ioc 0 a)
    change Integrable G μ
    have : IsFiniteMeasure μ := ⟨by
      change (volume : Measure ℝ).restrict (Ioc 0 a) univ < (⊤ : ENNReal)
      rw [Measure.restrict_apply_univ]
      exact measure_Ioc_lt_top⟩
    have hmem : ∀ᵐ s ∂μ, s ∈ Ioc 0 a := ae_restrict_mem measurableSet_Ioc
    have hmeas : AEStronglyMeasurable G μ := by
      refine (aestronglyMeasurable_deriv P μ).congr ?_
      filter_upwards [hmem] with s hs using (hderiv s hs.1).deriv
    refine (integrable_const (2 * C) : Integrable (fun _ : ℝ => 2 * C) μ).mono' hmeas ?_
    filter_upwards [hmem] with s hs using hbound s hs.1

  have hcont : ContinuousOn P (Icc 0 a) := by
    intro s hs
    rcases hs.1.eq_or_lt with hz | hp
    · subst s
      exact hzero.continuousWithinAt
    · exact (hderiv s hp).continuousAt.continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hcont
    (fun s hs => hderiv s hs.1) hint
  simpa only [P, ite_eq_right ha.ne', ite_eq_left rfl] using hFTC.symm

end Schauder
