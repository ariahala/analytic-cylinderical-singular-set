import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Radial traces and absolute translation bounds -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A linear approximation to a spine value determines the radial trace. -/
theorem tendsto_radialTrace_of_norm_sub_le_mul {f : ℝ → E} {a : E} {rMax R : ℝ}
    (h : ∀ r ∈ Ioo 0 rMax, ‖f r - a‖ ≤ r * R) :
    Tendsto f (𝓝[Ioo 0 rMax] 0) (𝓝 a) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun r : ℝ => r * R) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact h t ht
  · have ht : Tendsto (fun r : ℝ => r * R) (𝓝 0) (𝓝 (0 * R)) :=
      (continuous_id.mul continuous_const).continuousAt
    simpa only [zero_mul] using ht.mono_left nhdsWithin_le_nhds

/-- The mean-value bound up to the spine uses the trace value and a derivative
bound on the punctured radial interval. -/
theorem norm_sub_le_mul_of_radialTrace {f : ℝ → E} {a : E} {rMax L r : ℝ}
    (hr : r ∈ Ioo 0 rMax) (htrace : Tendsto f (𝓝[Ioo 0 rMax] 0) (𝓝 a))
    (hd : ∀ t ∈ Ioo 0 rMax, DifferentiableAt ℝ f t)
    (hbound : ∀ t ∈ Ioo 0 rMax, ‖deriv f t‖ ≤ L) :
    ‖f r - a‖ ≤ L * r := by
  have : NeBot (𝓝[Ioo (0 : ℝ) rMax] 0) := left_nhdsWithin_Ioo_neBot (hr.1.trans hr.2)
  have hleft : Tendsto (fun t => ‖f r - f t‖) (𝓝[Ioo 0 rMax] 0) (𝓝 ‖f r - a‖) :=
    (tendsto_const_nhds.sub htrace).norm
  have hright : Tendsto (fun t => L * (r - t)) (𝓝[Ioo 0 rMax] 0) (𝓝 (L * r)) := by
    have ht : ContinuousAt (fun t : ℝ => L * (r - t)) 0 :=
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt
    simpa only [sub_zero] using ht.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hleft hright ?_
  have hlt : ∀ᶠ t : ℝ in 𝓝[Ioo (0 : ℝ) rMax] 0, t < r :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.1)
  filter_upwards [self_mem_nhdsWithin, hlt] with t ht htr
  have h := (convex_Ioo (0 : ℝ) rMax).norm_image_sub_le_of_norm_deriv_le hd hbound ht hr
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htr.le)] using h

variable {n : ℕ}

/-- A bound on the radial component of the physical differential controls
the value of the translation using its trace at the spine. -/
theorem norm_translation_le_of_radialTrace {F : Point n → E} {a : E} {y : Vec n}
    {rMax L r : ℝ} (hr : r ∈ Ioo 0 rMax)
    (htrace : Tendsto (fun t => F (t, y)) (𝓝[Ioo 0 rMax] 0) (𝓝 a))
    (hd : ∀ t ∈ Ioo 0 rMax, DifferentiableAt ℝ F (t, y))
    (hbound : ∀ t ∈ Ioo 0 rMax, ‖fderiv ℝ F (t, y) ((1, 0) : Point n)‖ ≤ L) :
    ‖F (r, y)‖ ≤ ‖a‖ + L * r := by
  have hD (t : ℝ) (ht : t ∈ Ioo 0 rMax) :
      HasDerivAt (fun s : ℝ => F (s, y)) (fderiv ℝ F (t, y) ((1, 0) : Point n)) t :=
    (hd t ht).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  have hdiff := norm_sub_le_mul_of_radialTrace hr htrace
    (fun t ht => (hD t ht).differentiableAt) (fun t ht => by rw [(hD t ht).deriv]; exact hbound t ht)
  calc
    ‖F (r, y)‖ = ‖a + (F (r, y) - a)‖ := by rw [add_comm, sub_add_cancel]
    _ ≤ ‖a‖ + ‖F (r, y) - a‖ := norm_add_le _ _
    _ ≤ ‖a‖ + L * r := add_le_add le_rfl hdiff

omit [NormedSpace ℝ E] in
/-- A positive radial power in the derivative error gives the frozen derivative
as the limit along a fixed ray of the punctured base. -/
theorem tendsto_radialDerivative_of_rpow_error {f' : ℝ → E} {a : E} {rMax D σ : ℝ}
    (hσ : 0 < σ) (h : ∀ r ∈ Ioo 0 rMax, ‖f' r - a‖ ≤ D * r ^ σ) :
    Tendsto f' (𝓝[Ioo 0 rMax] 0) (𝓝 a) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun r : ℝ => D * r ^ σ) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact h t ht
  · have ht : ContinuousAt (fun r : ℝ => D * r ^ σ) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 σ (.inr hσ.le))
    simpa only [Real.zero_rpow hσ.ne', mul_zero] using ht.tendsto.mono_left nhdsWithin_le_nhds

end Schauder.Analyticity
