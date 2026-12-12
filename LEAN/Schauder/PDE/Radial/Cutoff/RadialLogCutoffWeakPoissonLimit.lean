import Schauder.PDE.Radial.Cutoff.RadialLogCutoffMainTermLimit

namespace Schauder

open Filter MeasureTheory
open scoped Topology

/-- Pass a cutoff test identity to the limit when both error terms vanish in `L¹`. -/
theorem integral_eq_of_radialLogCutoff_test_limit
    {E V : Type*} [MeasurableSpace E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {μ : Measure E}
    (F G : E → V) (χ : ℕ → E → ℝ) (M L : ℕ → E → V)
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hχm : ∀ j, AEStronglyMeasurable (χ j) μ)
    (hχb : ∀ j, ∀ᵐ x ∂μ, ‖χ j x‖ ≤ 1)
    (hχlim : ∀ᵐ x ∂μ, Tendsto (fun j : ℕ => χ j x) atTop (𝓝 1))
    (hM : ∀ j, Integrable (M j) μ)
    (hL : ∀ j, Integrable (L j) μ)
    (hMlim : Tendsto (fun j : ℕ => ∫ x, ‖M j x‖ ∂μ) atTop (𝓝 0))
    (hLlim : Tendsto (fun j : ℕ => ∫ x, ‖L j x‖ ∂μ) atTop (𝓝 0))
    (htest : ∀ᶠ j : ℕ in atTop,
      (∫ x, χ j x • (F x - G x) ∂μ) +
        (∫ x, M j x ∂μ) + (∫ x, L j x ∂μ) = 0) :
    (∫ x, F x ∂μ) = ∫ x, G x ∂μ := by
  have hres : Integrable (fun x => F x - G x) μ := hF.sub hG
  have hmain :
      Tendsto (fun j : ℕ => ∫ x, χ j x • (F x - G x) ∂μ)
        atTop (𝓝 (∫ x, F x - G x ∂μ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x => ‖F x - G x‖) ?_ hres.norm ?_ ?_
    · intro j
      exact (hχm j).smul hres.aestronglyMeasurable
    · intro j
      filter_upwards [hχb j] with x hx
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
    · filter_upwards [hχlim] with x hx
      have hconst :
          Tendsto (fun _ : ℕ => F x - G x) atTop (𝓝 (F x - G x)) :=
        tendsto_const_nhds
      simpa only [one_smul] using hx.smul hconst
  have herror (A : ℕ → E → V)
      (hA : Tendsto (fun j : ℕ => ∫ x, ‖A j x‖ ∂μ) atTop (𝓝 0)) :
      Tendsto (fun j : ℕ => ∫ x, A j x ∂μ) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hA ε hε] with j hj
    rw [dist_zero_right]
    rw [dist_zero_right, Real.norm_eq_abs] at hj
    exact (norm_integral_le_integral_norm (A j)).trans_lt
      ((le_abs_self _).trans_lt hj)
  have hsum :
      Tendsto (fun j : ℕ =>
        (∫ x, χ j x • (F x - G x) ∂μ) +
          (∫ x, M j x ∂μ) + (∫ x, L j x ∂μ))
        atTop (𝓝 (∫ x, F x - G x ∂μ)) := by
    simpa only [add_zero] using (hmain.add (herror M hMlim)).add (herror L hLlim)
  have heventually :
      (fun j : ℕ =>
        (∫ x, χ j x • (F x - G x) ∂μ) +
          (∫ x, M j x ∂μ) + (∫ x, L j x ∂μ)) =ᶠ[atTop]
        (fun _ : ℕ => (0 : V)) := htest
  have hres_zero : (∫ x, F x - G x ∂μ) = 0 :=
    tendsto_nhds_unique hsum ((tendsto_congr' heventually).2 tendsto_const_nhds)
  rw [integral_sub hF hG] at hres_zero
  exact sub_eq_zero.mp hres_zero

end Schauder
