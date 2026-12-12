import Schauder.PDE.Heat.ScalarCutoff.HeatCutoffSourceFixedTimeGradient
import Schauder.PDE.Heat.Kernel.HeatKernelScaling
import Mathlib.MeasureTheory.Integral.Prod

namespace Schauder

open MeasureTheory Set
open scoped NNReal RealInnerProductSpace Topology

/-- The spatial directional-gradient integral is integrable at every positive
square time for an almost-everywhere bounded source. -/
theorem integrable_heatGradient_cutoffSource_squareTime
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : Vec d → V} {M : ℝ≥0}
    (hF : AEStronglyMeasurable F volume) (hM : ∀ᵐ y ∂volume, ‖F y‖ ≤ (M : ℝ))
    (x e : Vec d) {s : ℝ} (hs : 0 < s) :
    Integrable (fun y => fderiv ℝ (heatKernel (s ^ 2)) (x - y) e • F y) :=
  (integrable_and_norm_heatGradient_cutoffSource_fixedTime hF hM M.coe_nonneg
    (pow_pos hs 2) x e).1

private theorem norm_heatGradient_cutoffSource_squareTime_le
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : Vec d → V} {M : ℝ≥0}
    (hF : AEStronglyMeasurable F volume) (hM : ∀ᵐ y ∂volume, ‖F y‖ ≤ (M : ℝ))
    (x e : Vec d) {s : ℝ} (hs : 0 < s) :
    ‖(2 * s) • (∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) e • F y)‖ ≤
      2 * (M : ℝ) * ‖e‖ * (∫ z : Vec d, ‖fderiv ℝ (heatKernel 1) z‖) := by
  let J := ∫ z : Vec d, ‖fderiv ℝ (heatKernel 1) z‖
  have hfixed := (integrable_and_norm_heatGradient_cutoffSource_fixedTime
    hF hM M.coe_nonneg (pow_pos hs 2) x e).2
  rw [Real.sqrt_sq_eq_abs, abs_of_pos hs] at hfixed
  have hJac : 0 ≤ 2 * s := mul_nonneg (by norm_num) hs.le
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hJac]
  calc
    _ ≤ (2 * s) * ((M : ℝ) * ‖e‖ * s⁻¹ * J) :=
      mul_le_mul_of_nonneg_left hfixed hJac
    _ = 2 * (M : ℝ) * ‖e‖ * J := by
      rw [show (2 * s) * ((M : ℝ) * ‖e‖ * s⁻¹ * J) =
        (s * s⁻¹) * (2 * (M : ℝ) * ‖e‖ * J) by ring,
        mul_inv_cancel₀ hs.ne', one_mul]

private theorem squareTime_heatGaussian_hasFDerivAt {d : ℕ} (z : Vec d) :
    HasFDerivAt (heatGaussian : Vec d → ℝ)
      ((-(1 : ℝ) / 2 * heatGaussian z) • innerSL ℝ z) z := by
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (-(1 : ℝ) / 4)).exp
  have harg (w : Vec d) : (-(1 : ℝ) / 4) * ‖w‖ ^ 2 = -(‖w‖ ^ 2) / 4 := by
    ring
  have hcoeff (r : ℝ) : r * ((-(1 : ℝ) / 4) * 2) = -(1 : ℝ) / 2 * r := by
    ring
  change HasFDerivAt (fun w : Vec d => Real.exp (-(‖w‖ ^ 2) / 4))
    ((-(1 : ℝ) / 2 * Real.exp (-(‖z‖ ^ 2) / 4)) • innerSL ℝ z) z
  simpa only [harg, two_nsmul, ← two_smul ℝ, smul_smul, hcoeff] using h

private theorem squareTime_heatKernel_one_hasFDerivAt {d : ℕ} (z : Vec d) :
    HasFDerivAt (heatKernel 1 : Vec d → ℝ)
      ((∫ w : Vec d, heatGaussian w)⁻¹ •
        ((-(1 : ℝ) / 2 * heatGaussian z) • innerSL ℝ z)) z := by
  have hprofile : (heatKernel 1 : Vec d → ℝ) =
      fun w => (∫ u : Vec d, heatGaussian u)⁻¹ * heatGaussian w := by
    funext w
    simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]
  rw [hprofile]
  exact (squareTime_heatGaussian_hasFDerivAt z).const_mul _

private theorem squareTime_heatKernel_one_fderiv_continuous {d : ℕ} :
    Continuous (fun z : Vec d => fderiv ℝ (heatKernel 1) z) := by
  have hGaussian : Continuous (heatGaussian : Vec d → ℝ) :=
    continuous_iff_continuousAt.mpr fun z =>
      (squareTime_heatGaussian_hasFDerivAt z).continuousAt
  simp_rw [(squareTime_heatKernel_one_hasFDerivAt _).fderiv]
  exact (continuous_const :
    Continuous (fun _ : Vec d => (∫ w : Vec d, heatGaussian w)⁻¹)).smul
      (((continuous_const : Continuous (fun _ : Vec d => -(1 : ℝ) / 2)).mul
        hGaussian).smul (innerSL ℝ).continuous)

private theorem squareTime_heatKernel_fderiv {d : ℕ} {s : ℝ}
    (hs : 0 < s) (z : Vec d) :
    fderiv ℝ (heatKernel (s ^ 2)) z =
      (s⁻¹) ^ (d + 1) • fderiv ℝ (heatKernel 1) (s⁻¹ • z) := by
  let D : Vec d →L[ℝ] Vec d := s⁻¹ • ContinuousLinearMap.id ℝ (Vec d)
  have hD (w : Vec d) : D w = s⁻¹ • w := rfl
  have hdim : Module.finrank ℝ (Vec d) = d := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d
    simp
  have hkernel : (heatKernel (s ^ 2) : Vec d → ℝ) =
      fun w => (s⁻¹) ^ d * heatKernel 1 (D w) := by
    funext w
    simp only [heatKernel_eq_inv_sqrt_pow_mul_unit (pow_pos hs 2), hdim, hD,
      Real.sqrt_sq_eq_abs, abs_of_pos hs, inv_pow]
  have hchain := (squareTime_heatKernel_one_hasFDerivAt (D z)).comp z D.hasFDerivAt
  have hscaled := (hchain.const_mul ((s⁻¹) ^ d)).fderiv
  change fderiv ℝ (fun w : Vec d => (s⁻¹) ^ d * heatKernel 1 (D w)) z = _ at hscaled
  rw [hkernel, hscaled, ← (squareTime_heatKernel_one_hasFDerivAt (D z)).fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, hD, map_smul, smul_smul, pow_succ]


private theorem aestronglyMeasurable_heatGradient_cutoffSource_squareTime
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : Vec d → V} (hF : AEStronglyMeasurable F volume) (x e : Vec d) :
    AEStronglyMeasurable
      (fun s : ℝ => (2 * s) • (∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) e • F y))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let Q (s : ℝ) (y : Vec d) : ℝ :=
    (s⁻¹) ^ (d + 1) * fderiv ℝ (heatKernel 1) (s⁻¹ • (x - y)) e
  let P (s : ℝ) : V := ∫ y : Vec d, Q s y • hF.mk F y
  have hinv : Measurable (fun p : ℝ × Vec d => p.1⁻¹) :=
    measurable_inv.comp measurable_fst
  have harg : Measurable (fun p : ℝ × Vec d => p.1⁻¹ • (x - p.2)) :=
    hinv.smul (measurable_const.sub measurable_snd)
  have hdir : Continuous (fun z : Vec d => fderiv ℝ (heatKernel 1) z e) :=
    squareTime_heatKernel_one_fderiv_continuous.clm_apply continuous_const
  have hQ : Measurable (fun p : ℝ × Vec d => Q p.1 p.2) :=
    (hinv.pow_const (d + 1)).mul (hdir.measurable.comp harg)
  have hprod : StronglyMeasurable (fun p : ℝ × Vec d => Q p.1 p.2 • hF.mk F p.2) :=
    hQ.stronglyMeasurable.smul
      (hF.stronglyMeasurable_mk.comp_measurable measurable_snd)
  have hparam : StronglyMeasurable P :=
    hprod.integral_prod_right' (ν := (volume : Measure (Vec d)))
  have hfactor : Measurable (fun s : ℝ => 2 * s) := measurable_const.mul measurable_id
  refine (hfactor.stronglyMeasurable.smul hparam).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))] with s hs
  -- The globally measurable dilation formula agrees with the kernel at positive times.
  apply congrArg (fun v : V => (2 * s) • v)
  unfold P
  apply integral_congr_ae
  filter_upwards [hF.ae_eq_mk] with y hy
  rw [squareTime_heatKernel_fderiv hs.1, hy]
  simp only [Q, smul_apply, smul_eq_mul]

/-- The square-time Jacobian cancels the inverse square-root gradient bound.
The resulting spatial convolution is time-integrable on `(0, 1)`. -/
theorem integrableOn_and_integral_norm_heatGradient_cutoffSource_squareTime
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : Vec d → V} {M : ℝ≥0}
    (hF : AEStronglyMeasurable F volume) (hM : ∀ᵐ y ∂volume, ‖F y‖ ≤ (M : ℝ))
    (x e : Vec d) :
    let G (s : ℝ) := (2 * s) • (∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) e • F y)
    let J := ∫ z : Vec d, ‖fderiv ℝ (heatKernel 1) z‖
    IntegrableOn G (Ioo (0 : ℝ) 1) ∧
      (∫ s in Ioo (0 : ℝ) 1, ‖G s‖) ≤ 2 * (M : ℝ) * ‖e‖ * J := by
  let G (s : ℝ) := (2 * s) • (∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) e • F y)
  let J := ∫ z : Vec d, ‖fderiv ℝ (heatKernel 1) z‖
  let C := 2 * (M : ℝ) * ‖e‖ * J
  let μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  change Integrable G μ ∧ (∫ s, ‖G s‖ ∂μ) ≤ C
  haveI : IsFiniteMeasure μ := ⟨by
    change (volume : Measure ℝ).restrict (Ioo 0 1) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top⟩
  have hmeas : AEStronglyMeasurable G μ :=
    aestronglyMeasurable_heatGradient_cutoffSource_squareTime hF x e
  have hbound : ∀ᵐ s ∂μ, ‖G s‖ ≤ C := by
    have hmem : ∀ᵐ s ∂μ, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem] with s hs
    exact norm_heatGradient_cutoffSource_squareTime_le hF hM x e hs.1
  have hconst : Integrable (fun _ : ℝ => C) μ := integrable_const C
  have hG : Integrable G μ := hconst.mono' hmeas hbound
  refine ⟨hG, ?_⟩
  calc
    _ ≤ ∫ _ : ℝ, C ∂μ := integral_mono_ae hG.norm hconst hbound
    _ = C := by
      rw [integral_const, measureReal_def]
      change ((volume : Measure ℝ).restrict (Ioo 0 1) univ).toReal • C = C
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
        ENNReal.toReal_one, one_smul]

end Schauder
