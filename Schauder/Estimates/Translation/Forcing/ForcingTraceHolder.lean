import Schauder.Estimates.Translation.Forcing.ForcingSpineLimit

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

open Filter
open scoped ENNReal NNReal Topology

private theorem eventually_mem_unit_radial_interval :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Set.Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Set.Iio (1 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  filter_upwards [hpos, hlt] with r hr₀ hr₁
  exact ⟨hr₀, hr₁⟩

private theorem tendsto_radial_into_unit_cylinder {n : ℕ}
    (y : Metric.ball (0 : Vec n) 1) :
    Tendsto (fun r : ℝ => (r, y.val)) (𝓝[>] (0 : ℝ))
      (𝓝[cylinder n 1] (0, y.val)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun r : ℝ => (r, y.val)) :=
      continuous_id.prodMk continuous_const
    have hzero : Tendsto (fun r : ℝ => (r, y.val)) (𝓝 (0 : ℝ)) (𝓝 (0, y.val)) :=
      hcont.continuousAt
    exact hzero.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_unit_radial_interval] with r hr
    exact ⟨hr, y.property⟩

/-- The forcing trace on the spine satisfies the interior Hölder bound
with the same constant. -/
theorem exists_holder_forcing_trace {n : ℕ} {α : ℝ≥0} {f : Point n → E}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hf : cylHolder α 1 f < ⊤) :
    ∃ F : Metric.ball (0 : Vec n) 1 → E,
      (∀ y, has_spine_value 1 f y.val (F y)) ∧
      ∀ y z, ‖F y - F z‖ ≤ (cylHolder α 1 f).toReal * ‖y.val - z.val‖ ^ (α : ℝ) := by
  have hex (y : Metric.ball (0 : Vec n) 1) :
      ∃ b : E, has_spine_value 1 f y.val b :=
    exists_forcing_spine_value hα₀ hα₁ hf y.property
  let F : Metric.ball (0 : Vec n) 1 → E := fun y => Classical.choose (hex y)
  have hF (y : Metric.ball (0 : Vec n) 1) : has_spine_value 1 f y.val (F y) :=
    Classical.choose_spec (hex y)
  refine ⟨F, hF, ?_⟩
  intro y z
  have hradial (w : Metric.ball (0 : Vec n) 1) :
      Tendsto (fun r : ℝ => f (r, w.val)) (𝓝[>] (0 : ℝ)) (𝓝 (F w)) :=
    (show Tendsto f (𝓝[cylinder n 1] (0, w.val)) (𝓝 (F w)) from hF w).comp
      (tendsto_radial_into_unit_cylinder w)
  have hnorm :
      Tendsto (fun r : ℝ => ‖f (r, y.val) - f (r, z.val)‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖F y - F z‖) :=
    ((hradial y).sub (hradial z)).norm
  apply le_of_tendsto hnorm
  filter_upwards [eventually_mem_unit_radial_interval] with r hr
  have hy : (r, y.val) ∈ cylinder n 1 := ⟨hr, y.property⟩
  have hz : (r, z.val) ∈ cylinder n 1 := ⟨hr, z.property⟩
  simpa only [jointDist, sub_self, abs_zero, zero_add] using
    norm_sub_le_cylHolder_mul hα₀ hα₁ hf hy hz

end Schauder
