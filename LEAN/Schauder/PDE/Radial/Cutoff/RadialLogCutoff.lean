import Schauder.PDE.Radial.Cutoff.RadialLogCutoffDerivatives

open Filter Set
open scoped ContDiff Topology

namespace Schauder

/-- A smooth logarithmic cutoff, with a zero neighborhood of the radial axis. -/
noncomputable def radialLogCutoff (L r : ℝ) : ℝ :=
  if 0 < r then Real.smoothTransition (2 + Real.log r / L) else 0

/-- The cutoff is smooth, vanishes on the inner collar, and is one outside the outer collar. -/
theorem radialLogCutoff_properties (L : ℝ) (hL : 0 < L) :
    ContDiff ℝ ∞ (radialLogCutoff L) ∧
      (∀ r ≤ Real.exp (-2 * L), radialLogCutoff L r = 0) ∧
      (∀ r ≥ Real.exp (-L), radialLogCutoff L r = 1) ∧
      (∀ r, 0 ≤ radialLogCutoff L r ∧ radialLogCutoff L r ≤ 1) := by
  have hzero (r : ℝ) (hr : r ≤ Real.exp (-2 * L)) : radialLogCutoff L r = 0 := by
    by_cases hp : 0 < r
    · rw [radialLogCutoff, if_pos hp]
      apply Real.smoothTransition.zero_of_nonpos
      have hl : Real.log r ≤ -2 * L := (Real.log_le_iff_le_exp hp).2 hr
      have hd : Real.log r / L ≤ -2 := (div_le_iff₀ hL).2 hl
      linarith only [hd]
    · exact if_neg hp
  have hone (r : ℝ) (hr : Real.exp (-L) ≤ r) : radialLogCutoff L r = 1 := by
    have hp : 0 < r := (Real.exp_pos _).trans_le hr
    rw [radialLogCutoff, if_pos hp]
    apply Real.smoothTransition.one_of_one_le
    have hl : -L ≤ Real.log r := (Real.le_log_iff_exp_le hp).2 hr
    have hd : -1 ≤ Real.log r / L := (le_div_iff₀ hL).2 (by simpa using hl)
    linarith only [hd]
  refine ⟨contDiff_iff_contDiffAt.2 ?_, hzero, hone, ?_⟩
  · intro r
    by_cases hr : 0 < r
    · have hlog : ContDiffAt ℝ ∞ Real.log r := Real.contDiffAt_log.2 hr.ne'
      have hin : ContDiffAt ℝ ∞ (fun t : ℝ => 2 + Real.log t / L) r :=
        contDiffAt_const.add (hlog.div contDiffAt_const hL.ne')
      apply (Real.smoothTransition.contDiffAt.comp r hin).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact if_pos (show 0 < t from ht)
    · have hlt : r < Real.exp (-2 * L) := (le_of_not_gt hr).trans_lt (Real.exp_pos _)
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℝ)) r).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact hzero t (show t < Real.exp (-2 * L) from ht).le
  · intro r
    by_cases hr : 0 < r
    · rw [radialLogCutoff, if_pos hr]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [radialLogCutoff, if_neg hr]
      exact ⟨le_rfl, zero_le_one⟩

end Schauder
