import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySmoothedMass
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The limit from smooth radial cutoffs to open balls -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

open private radialCutoffArgument from Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySmoothedMass

variable {D : ℕ}

private noncomputable def ballCutoff (j : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (((j : ℝ) + 1) * (1 - t))

private theorem ballCutoff_zero (j : ℕ) {t : ℝ} (ht : 1 ≤ t) : ballCutoff j t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht))

private theorem tendsto_smoothedNormalizedMass_ball (N : ℕ) (μ : Measure (Vec D))
    [IsLocallyFiniteMeasure μ] (c : Vec D) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun j => smoothedNormalizedMass N μ c (ballCutoff j) ρ) atTop
      (𝓝 (ρ ^ (-(N : ℤ)) * μ.real (ball c ρ))) := by
  let K := closedBall c ρ
  let V := ball c ρ
  let b := ρ ^ (-(N : ℤ))
  let F (j : ℕ) (x : Vec D) := b * ballCutoff j (radialCutoffArgument c ρ x)
  have hb : 0 ≤ b := zpow_nonneg hρ.le _
  have hK : IsCompact K := isCompact_closedBall _ _
  have hV : MeasurableSet V := isOpen_ball.measurableSet
  have hA (x : Vec D) : radialCutoffArgument c ρ x < 1 ↔ x ∈ V := by
    rw [radialCutoffArgument, div_lt_iff₀ (sq_pos_of_pos hρ), one_mul]
    change ‖x - c‖ ^ 2 < ρ ^ 2 ↔ x ∈ ball c ρ
    rw [mem_ball, dist_eq_norm]
    exact pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le (by decide : (2 : ℕ) ≠ 0)
  have hcont (j : ℕ) : Continuous (F j) := by
    have ht : Continuous (radialCutoffArgument c ρ) :=
      (continuous_id.sub continuous_const).norm.pow 2 |>.div_const _
    exact continuous_const.mul (Real.smoothTransition.continuous.comp
      (continuous_const.mul (continuous_const.sub ht)))
  have hbound (j : ℕ) (x : Vec D) : ‖F j x‖ ≤ b := by
    have hn : 0 ≤ F j x := mul_nonneg hb (Real.smoothTransition.nonneg _)
    rw [Real.norm_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hb).trans_eq (mul_one _)
  have hlim (x : Vec D) : Tendsto (fun j => F j x) atTop (𝓝 (V.indicator (fun _ => b) x)) := by
    by_cases hx : x ∈ V
    · have hp : 0 < 1 - radialCutoffArgument c ρ x := sub_pos.mpr ((hA x).2 hx)
      obtain ⟨J, hJ⟩ := exists_nat_ge ((1 - radialCutoffArgument c ρ x)⁻¹)
      have hnear : (fun j => F j x) =ᶠ[atTop] fun _ => b := by
        filter_upwards [eventually_ge_atTop J] with j hj
        have hlarge : 1 ≤ ((j : ℝ) + 1) * (1 - radialCutoffArgument c ρ x) := by
          apply (div_le_iff₀ hp).mp
          rw [one_div]
          exact hJ.trans ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one))
        simp only [F, ballCutoff, Real.smoothTransition.one_of_one_le hlarge, mul_one]
      rw [indicator_of_mem hx]
      exact tendsto_const_nhds.congr' hnear.symm
    · have ht := le_of_not_gt (fun h => hx ((hA x).1 h))
      have hzero (j : ℕ) : F j x = 0 := by simp only [F, ballCutoff_zero j ht, mul_zero]
      simp only [indicator_of_notMem hx, hzero]
      exact tendsto_const_nhds
  have : IsFiniteMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hDC := tendsto_integral_of_dominated_convergence (μ := μ.restrict K) (F := F)
    (f := V.indicator (fun _ => b)) (fun _ => b)
    (fun j => (hcont j).aestronglyMeasurable) (integrable_const b)
    (fun j => Eventually.of_forall (hbound j)) (Eventually.of_forall hlim)
  have htarget : (∫ x in K, V.indicator (fun _ => b) x ∂μ) = b * μ.real V := by
    rw [integral_indicator_const b hV, Measure.real, Measure.restrict_apply hV, inter_eq_left.mpr ball_subset_closedBall]
    change (μ V).toReal • b = b * (μ V).toReal
    rw [smul_eq_mul, mul_comm]
  rw [htarget] at hDC
  refine hDC.congr' (Eventually.of_forall fun j => ?_)
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hxV : x ∉ V := fun hxV => hx (ball_subset_closedBall hxV)
  have ht := le_of_not_gt (fun h => hxV ((hA x).1 h))
  simp only [F, ballCutoff_zero j ht, mul_zero]

/-- Normalized masses of open balls are monotone in the positive radius
for a locally finite multiplicity-one stationary varifold. -/
theorem IsMultiplicityOneStationary.monotoneOn_normalizedBallMass {N : ℕ} {M : VarifoldMeasure D}
    (hM : IsMultiplicityOneStationary N M) (c : Vec D) :
    MonotoneOn (fun ρ : ℝ => ρ ^ (-(N : ℤ)) * (weight M).real (ball c ρ)) (Ioi 0) := by
  have : IsLocallyFiniteMeasure (weight M) := hM.1
  intro r hr R hR hrR
  have hmono (j : ℕ) : Antitone (ballCutoff j) := fun x y hxy =>
    Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (sub_le_sub_left hxy 1) (by positivity))
  have hsmooth (j : ℕ) : ContDiff ℝ 1 (ballCutoff j) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  exact le_of_tendsto_of_tendsto
    (tendsto_smoothedNormalizedMass_ball N (weight M) c hr) (tendsto_smoothedNormalizedMass_ball N (weight M) c hR)
    (Eventually.of_forall fun j =>
      (hM.monotoneOn_smoothedNormalizedMass c (hsmooth j) (fun _ => ballCutoff_zero j)
        (fun _ _ => (hmono j).deriv_nonpos)) hr hR hrR)

end Schauder.Analyticity
