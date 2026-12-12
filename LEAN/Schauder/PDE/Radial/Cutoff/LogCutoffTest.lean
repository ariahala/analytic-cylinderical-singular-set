import Schauder.PDE.Radial.Cutoff.RadialLogCutoff

namespace Schauder

open Filter Set
open scoped ContDiff Topology

/-- Applying the logarithmic cutoff to the radial norm is smooth at the origin
because the cutoff is zero in a neighborhood of the origin. -/
theorem contDiff_radialLogCutoff_norm (k : ℕ) (L : ℝ) (hL : 0 < L) :
    ContDiff ℝ ∞ (fun x : Vec k => radialLogCutoff L ‖x‖) := by
  obtain ⟨hcut, hzero, _, _⟩ := radialLogCutoff_properties L hL
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const :
      ContDiffAt ℝ ∞ (fun _ : Vec k => (0 : ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Vec k) (Real.exp_pos (-2 * L))] with y hy
    exact hzero _ (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hy).le)
  · exact hcut.contDiffAt.comp x (contDiffAt_norm ℝ hx)

/-- The cutoff turns a test into a test supported away from the radial axis. -/
theorem radialLogCutoff_mul_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (P : E →L[ℝ] Vec k) (L : ℝ) (hL : 0 < L)
    {Ω : Set E} {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    let ψ : E → ℝ := fun x => radialLogCutoff L ‖P x‖ * φ x
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω \ {x | P x = 0} := by
  intro ψ
  let χ : E → ℝ := fun x => radialLogCutoff L ‖P x‖
  have hχ : ContDiff ℝ ∞ χ := (contDiff_radialLogCutoff_norm k L hL).comp P.contDiff
  have hmul : ψ = χ * φ := rfl
  have hclosed : IsClosed {x : E | Real.exp (-2 * L) ≤ ‖P x‖} :=
    isClosed_le continuous_const P.continuous.norm
  have hradial : tsupport ψ ⊆ {x : E | Real.exp (-2 * L) ≤ ‖P x‖} := by
    apply closure_minimal _ hclosed
    intro x hx
    change Real.exp (-2 * L) ≤ ‖P x‖
    by_contra! hsmall
    apply hx
    change radialLogCutoff L ‖P x‖ * φ x = 0
    rw [(radialLogCutoff_properties L hL).2.1 _ hsmall.le, zero_mul]
  rw [hmul] at hradial ⊢
  refine ⟨hχ.mul hφ, hφc.mul_left, ?_⟩
  intro x hx
  have hxφ : x ∈ tsupport φ := tsupport_mul_subset_right (f := χ) hx
  refine ⟨hφΩ hxφ, ?_⟩
  intro hxzero
  have hxrad : Real.exp (-2 * L) ≤ ‖P x‖ := hradial hx
  change P x = 0 at hxzero
  rw [hxzero, norm_zero] at hxrad
  exact (Real.exp_pos (-2 * L)).not_ge hxrad

/-- At each positive radius the cutoff is eventually equal to one. -/
theorem radialLogCutoff_eventuallyEq_one {r : ℝ} (hr : 0 < r) :
    (fun L : ℝ => radialLogCutoff L r) =ᶠ[atTop] fun _ => 1 := by
  filter_upwards [eventually_ge_atTop (max 1 (-Real.log r))] with L hL
  have hLpos : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hlog : -L ≤ Real.log r := by
    have hLlog : -Real.log r ≤ L := (le_max_right _ _).trans hL
    linarith only [hLlog]
  exact (radialLogCutoff_properties L hLpos).2.2.1 r ((Real.le_log_iff_exp_le hr).1 hlog)

end Schauder
