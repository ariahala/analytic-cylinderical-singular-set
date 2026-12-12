module

public import Schauder.Estimates.Exceptional.ExceptionalFrequencyLaplacian
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation in logarithmic time commutes with a fixed Schwartz convolution. -/

public section

namespace Schauder

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Convolution SchwartzMap Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Uniform strip bounds justify differentiating a convolution on each finite
time interval. The kernel does not depend on time. -/
theorem exceptional_convolution_hasDerivAt (K : 𝓢(V, ℂ)) {u v : ℝ × V → ℂ}
    (hu : Continuous u) (hv : Continuous v)
    (hB : ∀ T, ∃ B : ℝ, ∀ t ≤ T, ∀ y, ‖u (t, y)‖ ≤ B ∧ ‖v (t, y)‖ ≤ B)
    (hd : ∀ t y, HasDerivAt (fun s ↦ u (s, y)) (v (t, y)) t)
    (t : ℝ) (y : V) :
    HasDerivAt (fun s ↦ ((K : V → ℂ) ⋆[lsmul ℂ ℂ] (fun z ↦ u (s, z))) y)
      (((K : V → ℂ) ⋆[lsmul ℂ ℂ] (fun z ↦ v (t, z))) y) t := by
  obtain ⟨B, hBnd⟩ := hB (t + 1)
  have hU (s : ℝ) : Continuous (fun z ↦ u (s, y - z)) :=
    hu.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hV (s : ℝ) : Continuous (fun z ↦ v (s, y - z)) :=
    hv.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Iio_mem_nhds (show t < t + 1 by linarith))
    (bound := fun z : V ↦ ‖K z‖ * B)
    (Eventually.of_forall fun s ↦ (K.continuous.mul (hU s)).aestronglyMeasurable)
    (integrable_schwartz_mul_of_bound K (hU t) (fun z ↦ (hBnd t (by linarith) (y - z)).1))
    (F' := fun s z ↦ K z * v (s, y - z))
    ((K.continuous.mul (hV t)).aestronglyMeasurable) ?_
    (K.integrable.norm.mul_const B) ?_).2
  · exact ae_of_all _ fun z s hs ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hBnd s hs.le (y - z)).2 (norm_nonneg _)
  · exact ae_of_all _ fun z s _ ↦ (hd s (y - z)).const_mul (K z)

/-- The pointwise time-slice bound bounds convolution by the (L¹) norm
of the fixed Schwartz kernel. -/
theorem exceptional_norm_convolution_le (K : 𝓢(V, ℂ)) {u : V → ℂ}
    {M : ℝ} (hM : ∀ y, ‖u y‖ ≤ M) (y : V) :
    ‖((K : V → ℂ) ⋆[lsmul ℂ ℂ] u) y‖ ≤ (∫ z, ‖K z‖) * M := by
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  calc
    _ ≤ ∫ z, ‖K z‖ * M := by
      apply norm_integral_le_of_norm_le (K.integrable.norm.mul_const M)
      exact ae_of_all _ fun z ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hM (y - z)) (norm_nonneg _)
    _ = _ := integral_mul_const M _

end Schauder
