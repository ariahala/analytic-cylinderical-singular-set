module

public import Schauder.Estimates.Exceptional.ExceptionalFrequencyConvolution
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Pointwise representatives and estimates for the low-pass kernels. -/

public section

namespace Schauder

open Filter MeasureTheory Metric ContinuousLinearMap
open scoped ENNReal FourierTransform Laplacian Convolution SchwartzMap Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem memLp_top_of_norm_le {g : V → ℂ} (hg : Continuous g)
    {C : ℝ} (h : ∀ x, ‖g x‖ ≤ C) : MemLp g ∞ (volume : Measure V) := by
  rw [memLp_iff, eLpNorm_exponent_top hg.aestronglyMeasurable]
  exact eLpNormEssSup_lt_top_of_ae_bound (ae_of_all _ h)

private theorem norm_Linfty_le_of_ae_eq {g : Lp ℂ ∞ (volume : Measure V)}
    {v : V → ℂ} (hg : g =ᵐ[volume] v) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖v x‖ ≤ C) : ‖g‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable g), ← ENNReal.toReal_ofReal hC]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [hg] with x hx
  rw [hx]
  exact h x

private theorem ae_norm_le_norm_Linfty (g : Lp ℂ ∞ (volume : Measure V)) :
    ∀ᵐ x ∂volume, ‖g x‖ ≤ ‖g‖ := by
  have htop := eLpNorm_exponent_top (Lp.aestronglyMeasurable g)
  filter_upwards [ae_le_eLpNormEssSup (f := (g : V → ℂ)) (μ := volume)] with x hx
  rw [Lp.norm_def, htop]
  simpa only [toReal_eNorm] using
    ENNReal.toReal_mono (htop ▸ Lp.eLpNorm_ne_top g) hx

private theorem norm_le_norm_Linfty_of_ae_eq {g : Lp ℂ ∞ (volume : Measure V)}
    {v : V → ℂ} (hg : g =ᵐ[volume] v) (hv : Continuous v) (x : V) : ‖v x‖ ≤ ‖g‖ := by
  have hae : ∀ᵐ x ∂volume, ‖v x‖ ≤ ‖g‖ := by
    filter_upwards [hg, ae_norm_le_norm_Linfty g] with x h h'
    rw [← h]
    exact h'
  have hclosed : IsClosed {x : V | ‖v x‖ ≤ ‖g‖} := isClosed_le hv.norm continuous_const
  have huniv := hclosed.ae_eq_univ_iff_eq (μ := volume) |>.mp
    (Filter.eventuallyEqSet_univ.mpr hae)
  exact show x ∈ {x : V | ‖v x‖ ≤ ‖g‖} from huniv ▸ Set.mem_univ x

/-- Convolution with a fixed integrable continuous kernel is jointly continuous on
a continuous family whose values are uniformly bounded on each past strip. -/
theorem continuous_exceptionalFrequency_convolution (K : 𝓢(V, ℂ)) {w : ℝ × V → ℂ}
    (hw : Continuous w) (hB : ∀ T, ∃ B : ℝ, ∀ t ≤ T, ∀ x : V, ‖w (t, x)‖ ≤ B) :
    Continuous (fun p : ℝ × V ↦ ((K : V → ℂ) ⋆[lsmul ℂ ℂ] (fun y ↦ w (p.1, y))) p.2) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  obtain ⟨B, hb⟩ := hB (p.1 + 1)
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  refine continuousAt_of_dominated (bound := fun z ↦ ‖K z‖ * B) ?_ ?_
    (K.integrable.norm.mul_const B) ?_
  · exact Eventually.of_forall fun a ↦
      (K.continuous.mul (hw.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable
  · have hnear : ∀ᶠ a : ℝ × V in 𝓝 p, a.1 < p.1 + 1 :=
      continuous_fst.continuousAt.tendsto.eventually_lt_const (by linarith)
    filter_upwards [hnear] with a ha
    exact ae_of_all _ fun z ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb a.1 ha.le (a.2 - z)) (norm_nonneg _)
  · exact ae_of_all _ fun z ↦
      (continuous_const.mul (hw.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))).continuousAt

/-- The slice bound of a classical low-pass convolution controls the pointwise
Laplacian-kernel convolution. This is the `L∞` Bernstein bound transferred
from the essential supremum to the continuous representatives. -/
theorem exists_exceptionalFrequency_convolution_pointwise_bound (χ : ContDiffBump (0 : V)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) {f : V → ℂ}, Continuous f →
      (∃ B : ℝ, ∀ y, ‖f y‖ ≤ B) →
      let K : 𝓢(V, ℂ) := 𝓕⁻ (exceptionalFrequencyCutoff χ j)
      ∀ M : ℝ, 0 ≤ M →
        (∀ y, ‖((K : V → ℂ) ⋆[lsmul ℂ ℂ] f) y‖ ≤ M) →
        ∀ y, ‖((Δ K : 𝓢(V, ℂ)) ⋆[lsmul ℂ ℂ] f) y‖ ≤
          C * ((2 : ℝ) ^ j * χ.rOut) ^ 2 * M := by
  obtain ⟨C, hC, hineq⟩ := exists_exceptionalFrequency_convolution_Linfty χ
  refine ⟨C, hC, ?_⟩
  intro j f hf hb K M hM hU y
  obtain ⟨B, hB⟩ := hb
  let hLp := memLp_top_of_norm_le hf hB
  let fLp := hLp.toLp f
  obtain ⟨u, g, -, -, hu, hg, hgn⟩ := hineq j fLp
  have hcoe : fLp =ᵐ[volume] f := hLp.coeFn_toLp
  rw [convolution_congr (lsmul ℂ ℂ) EventuallyEq.rfl hcoe] at hu hg
  have hc (A : 𝓢(V, ℂ)) : Continuous ((A : V → ℂ) ⋆[lsmul ℂ ℂ] f) := by
    have h := continuous_exceptionalFrequency_convolution A (w := fun p ↦ f p.2)
      (hf.comp continuous_snd) (fun _ ↦ ⟨B, fun _ _ ↦ hB⟩)
    exact h.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  exact (norm_le_norm_Linfty_of_ae_eq hg (hc (Δ K)) y).trans (hgn.trans
    (mul_le_mul_of_nonneg_left (norm_Linfty_le_of_ae_eq hu hM hU) (by positivity)))

/-- If every low-pass convolution of a bounded continuous function vanishes
pointwise, the function vanishes pointwise. -/
theorem eq_zero_of_exceptionalFrequency_convolution_eq_zero (χ : ContDiffBump (0 : V))
    {f : V → ℂ} (hf : Continuous f) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B)
    (h : ∀ j : ℕ, let K : 𝓢(V, ℂ) := 𝓕⁻ (exceptionalFrequencyCutoff χ j)
      (K : V → ℂ) ⋆[lsmul ℂ ℂ] f = 0) : f = 0 := by
  let hLp := memLp_top_of_norm_le hf hB
  let fLp := hLp.toLp f
  have hcoe : fLp =ᵐ[volume] f := hLp.coeFn_toLp
  obtain ⟨_, _, hconv⟩ := exists_exceptionalFrequency_convolution_Linfty χ
  have hm (j : ℕ) : TemperedDistribution.fourierMultiplierCLM ℂ
      (exceptionalFrequencyCutoff χ j) (fLp : 𝓢'(V, ℂ)) = 0 := by
    obtain ⟨u, _, hu, -, huc, -, -⟩ := hconv j fLp
    rw [convolution_congr (lsmul ℂ ℂ) EventuallyEq.rfl hcoe, h j] at huc
    rw [hu, Lp.eq_zero_iff_ae_eq_zero.mpr huc]
    exact (Lp.toTemperedDistributionCLM ℂ volume ∞).map_zero
  have hD := eq_zero_of_exceptionalFrequencyCutoff_eq_zero χ (fLp : 𝓢'(V, ℂ)) hm
  have hLp0 : fLp = 0 := by
    have hker : fLp ∈ (Lp.toTemperedDistributionCLM ℂ volume ∞).ker := hD
    rwa [Lp.ker_toTemperedDistributionCLM_eq_bot, Submodule.mem_bot] at hker
  exact MeasureTheory.Measure.eq_of_ae_eq (hcoe.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hLp0))
    hf continuous_const

end Schauder
