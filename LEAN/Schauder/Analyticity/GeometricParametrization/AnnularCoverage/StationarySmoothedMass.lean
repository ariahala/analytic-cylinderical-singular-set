import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryRadialCutoff
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Monotonicity of the smoothed normalized mass -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

variable {D : ℕ}

private noncomputable def radialCutoffArgument (c : Vec D) (ρ : ℝ) (x : Vec D) : ℝ := ‖x - c‖ ^ 2 / ρ ^ 2

/-- Normalized mass with a radial cutoff of the squared normalized distance. -/
noncomputable def smoothedNormalizedMass (N : ℕ) (μ : Measure (Vec D))
    (c : Vec D) (φ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ x, ρ ^ (-(N : ℤ)) * φ (radialCutoffArgument c ρ x) ∂μ

private noncomputable def normalizedMassDerivativeIntegrand (N : ℕ)
    (c : Vec D) (φ : ℝ → ℝ) (ρ : ℝ) (x : Vec D) : ℝ :=
  let t := radialCutoffArgument c ρ x
  ρ ^ (-(N : ℤ) - 1) * ((-(N : ℝ)) * φ t - 2 * deriv φ t * t)

private theorem hasDerivAt_normalizedMassIntegrand (N : ℕ) (c x : Vec D)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r => r ^ (-(N : ℤ)) * φ (radialCutoffArgument c r x))
      (normalizedMassDerivativeIntegrand N c φ ρ x) ρ := by
  have hr := hasDerivAt_id ρ
  have hdiv := (hasDerivAt_const ρ (‖x - c‖ ^ 2)).div (hr.pow 2) (pow_ne_zero _ hρ.ne')
  change HasDerivAt (fun r => radialCutoffArgument c r x)
    ((0 * ρ ^ 2 - ‖x - c‖ ^ 2 * (2 * ρ ^ (2 - 1 : ℕ) * 1)) / (ρ ^ 2) ^ 2) ρ at hdiv
  have hde : (0 * ρ ^ 2 - ‖x - c‖ ^ 2 * (2 * ρ ^ (2 - 1 : ℕ) * 1)) / (ρ ^ 2) ^ 2 =
      -2 * radialCutoffArgument c ρ x / ρ := by
    unfold radialCutoffArgument
    field_simp [hρ.ne']
    ring
  have hder := hde ▸ hdiv
  have hφ' := (hφ.differentiable (by simp) (radialCutoffArgument c ρ x)).hasDerivAt.comp ρ hder
  have hpow := hasDerivAt_zpow (-(N : ℤ)) ρ (Or.inl hρ.ne')
  have he : ρ ^ (-(N : ℤ)) = ρ ^ (-(N : ℤ) - 1) * ρ := by
    rw [← zpow_add_one₀ hρ.ne', sub_add_cancel]
  have hd := hpow.mul hφ'
  change HasDerivAt (fun r => r ^ (-(N : ℤ)) * φ (radialCutoffArgument c r x))
    (((( -(N : ℤ)) : ℝ) * ρ ^ (-(N : ℤ) - 1)) * φ (radialCutoffArgument c ρ x) +
      ρ ^ (-(N : ℤ)) * (deriv φ (radialCutoffArgument c ρ x) * (-2 * radialCutoffArgument c ρ x / ρ))) ρ at hd
  have hcoef : (((-(N : ℤ)) : ℝ) * ρ ^ (-(N : ℤ) - 1)) * φ (radialCutoffArgument c ρ x) +
      ρ ^ (-(N : ℤ)) * (deriv φ (radialCutoffArgument c ρ x) * (-2 * radialCutoffArgument c ρ x / ρ)) =
        normalizedMassDerivativeIntegrand N c φ ρ x := by
    simp only [normalizedMassDerivativeIntegrand, Int.cast_natCast]
    rw [he]
    field_simp [hρ.ne']
    ring
  exact hcoef ▸ hd

private theorem radialCutoffArgument_gt_one_of_outside {c x : Vec D} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hx : x ∉ closedBall c R) : 1 < radialCutoffArgument c ρ x := by
  have hrx : ρ < ‖x - c‖ := hρR.trans_lt (by simpa only [mem_closedBall, dist_eq_norm, not_le] using hx)
  rw [radialCutoffArgument, lt_div_iff₀ (sq_pos_of_pos hρ), one_mul]
  exact pow_lt_pow_left₀ hrx hρ.le (by decide : (2 : ℕ) ≠ 0)

/-- Differentiation of smoothed mass on a compact spatial set gives the
normalized scaling derivative for any locally finite measure. -/
theorem hasDerivAt_smoothedNormalizedMass (N : ℕ) (μ : Measure (Vec D)) [IsLocallyFiniteMeasure μ]
    (c : Vec D) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hzero : ∀ t, 1 ≤ t → φ t = 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (smoothedNormalizedMass N μ c φ)
      (∫ x, normalizedMassDerivativeIntegrand N c φ ρ x ∂μ) ρ := by
  let K := closedBall c (2 * ρ)
  let S := Ioo (ρ/2) (2*ρ)
  let W := Icc (ρ/2) (2*ρ) ×ˢ K
  let F (r : ℝ) (x : Vec D) := r ^ (-(N : ℤ)) * φ (radialCutoffArgument c r x)
  let F' := normalizedMassDerivativeIntegrand N c φ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hW : IsCompact W := isCompact_Icc.prod hK
  have hS : S ∈ 𝓝 ρ := Ioo_mem_nhds (by linarith only [hρ]) (by linarith only [hρ])
  have hρS : ρ ∈ S := mem_of_mem_nhds hS
  have hpos (z : ℝ × Vec D) (hz : z ∈ W) : 0 < z.1 :=
    (half_pos hρ).trans_le hz.1.1
  have hnorm : Continuous (fun x : Vec D => ‖x - c‖ ^ 2) := (continuous_id.sub continuous_const).norm.pow 2
  have hA (r : ℝ) : Continuous (radialCutoffArgument c r) := hnorm.div_const (r ^ 2)
  have hAW : ContinuousOn (fun z : ℝ × Vec D => radialCutoffArgument c z.1 z.2) W :=
    (hnorm.comp continuous_snd).continuousOn.div (continuous_fst.pow 2).continuousOn
      (fun z hz => pow_ne_zero _ (hpos z hz).ne')
  have hF (r : ℝ) : Continuous (F r) := continuous_const.mul (hφ.continuous.comp (hA r))
  have hF' (r : ℝ) : Continuous (F' r) := by
    change Continuous (fun x => r ^ (-(N : ℤ) - 1) *
      ((-(N : ℝ)) * φ (radialCutoffArgument c r x) -
        (2 * deriv φ (radialCutoffArgument c r x)) * radialCutoffArgument c r x))
    exact continuous_const.mul ((continuous_const.mul (hφ.continuous.comp (hA r))).sub
      ((continuous_const.mul (hφ.continuous_deriv_one.comp (hA r))).mul (hA r)))
  have hF'W : ContinuousOn (fun z : ℝ × Vec D => F' z.1 z.2) W := by
    change ContinuousOn (fun z : ℝ × Vec D => z.1 ^ (-(N : ℤ) - 1) *
      ((-(N : ℝ)) * φ (radialCutoffArgument c z.1 z.2) -
        (2 * deriv φ (radialCutoffArgument c z.1 z.2)) * radialCutoffArgument c z.1 z.2)) W
    exact (continuous_fst.continuousOn.zpow₀ _ (fun z hz => Or.inl (hpos z hz).ne')).mul
      ((continuousOn_const.mul (hφ.continuous.comp_continuousOn hAW)).sub
        ((continuousOn_const.mul (hφ.continuous_deriv_one.comp_continuousOn hAW)).mul hAW))
  obtain ⟨B,hB⟩ := hW.exists_bound_of_continuousOn hF'W
  have : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hBound : ∀ᵐ x ∂(μ.restrict K), ∀ r ∈ S, ‖F' r x‖ ≤ B := by
    filter_upwards [ae_restrict_mem (μ := μ) (isClosed_closedBall.measurableSet : MeasurableSet K)] with x hx r hr
    exact hB (r,x) ⟨Ioo_subset_Icc_self hr,hx⟩
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict K)
    (F := F) (F' := F') hS (Eventually.of_forall fun r => (hF r).aestronglyMeasurable)
    ((hF ρ).continuousOn.integrableOn_compact hK) (hF' ρ).aestronglyMeasurable
    hBound (integrable_const B) (Eventually.of_forall fun x r hr =>
      hasDerivAt_normalizedMassIntegrand N c x hφ ((half_pos hρ).trans hr.1))
  have hEq : smoothedNormalizedMass N μ c φ =ᶠ[𝓝 ρ] fun r => ∫ x in K, F r x ∂μ := by
    filter_upwards [hS] with r hr
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (μ := μ) (f := F r) ?_).symm
    intro x hx
    have ht := radialCutoffArgument_gt_one_of_outside ((half_pos hρ).trans hr.1) hr.2.le hx
    simp only [F, hzero _ ht.le, mul_zero]
  have hEq' : (∫ x in K, F' ρ x ∂μ) = ∫ x, F' ρ x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have ht := radialCutoffArgument_gt_one_of_outside hρ hρS.2.le hx
    have he : φ =ᶠ[𝓝 (radialCutoffArgument c ρ x)] (fun _ => 0) := by
      filter_upwards [Ioi_mem_nhds ht] with t ht'
      exact hzero t (le_of_lt (show 1 < t from ht'))
    have hdφ : deriv φ (radialCutoffArgument c ρ x) = 0 :=
      ((hasDerivAt_const _ 0).congr_of_eventuallyEq he).deriv
    simp only [F', normalizedMassDerivativeIntegrand, hzero _ ht.le, hdφ, mul_zero, zero_mul, sub_zero]
  exact hEq' ▸ hd.congr_of_eventuallyEq hEq

set_option maxHeartbeats 900000 in
/-- Smoothed normalized mass of a multiplicity-one stationary varifold is
monotone in the positive scale for every smooth decreasing radial cutoff. -/
theorem IsMultiplicityOneStationary.monotoneOn_smoothedNormalizedMass
    {N : ℕ} {M : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M)
    (c : Vec D) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hzero : ∀ t, 1 ≤ t → φ t = 0)
    (hdec : ∀ t, 0 ≤ t → deriv φ t ≤ 0) :
    MonotoneOn (smoothedNormalizedMass N (weight M) c φ) (Ioi 0) := by
  have : IsLocallyFiniteMeasure (weight M) := hM.1
  have hmass ρ (hρ : ρ ∈ Ioi (0 : ℝ)) := hasDerivAt_smoothedNormalizedMass N (weight M) c hφ hzero hρ
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun ρ hρ => (hmass ρ hρ).continuousAt.continuousWithinAt)
    (fun ρ hρ => (hmass ρ (interior_subset hρ)).differentiableAt.differentiableWithinAt)
  intro ρ hρ
  have hρ' : 0 < ρ := interior_subset hρ
  rw [(hmass ρ hρ').deriv]
  let ψ (t : ℝ) := φ (t / ρ ^ 2)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_id.div_const _)
  have hψ₀ (t : ℝ) (ht : ρ ^ 2 ≤ t) : ψ t = 0 :=
    hzero _ ((le_div_iff₀ (sq_pos_of_pos hρ')).mpr (by simpa only [one_mul] using ht))
  have hψ' (t : ℝ) : deriv ψ t = deriv φ (t / ρ ^ 2) / ρ ^ 2 := by
    have hdiv : HasDerivAt (fun s : ℝ => s / ρ ^ 2) (1 / ρ ^ 2) t := (hasDerivAt_id t).div_const _
    have hder : HasDerivAt φ (deriv φ (t / ρ ^ 2)) (t / ρ ^ 2) :=
      (hφ.differentiable (by simp) _).hasDerivAt
    have hd := (hder.comp t hdiv).deriv
    change deriv ψ t = deriv φ (t / ρ ^ 2) * (1 / ρ ^ 2) at hd
    simpa only [mul_one_div] using hd
  have hψdec (t : ℝ) (ht : 0 ≤ t) : deriv ψ t ≤ 0 := by
    rw [hψ' t]
    exact div_nonpos_of_nonpos_of_nonneg (hdec _ (div_nonneg ht (sq_nonneg _))) (sq_nonneg _)
  have hscale := hM.radial_cutoff_scaling_integral_nonneg c hρ'.le hψ hψ₀ hψdec
  have heq : (∫ x, normalizedMassDerivativeIntegrand N c φ ρ x ∂(weight M)) =
      ρ ^ (-(N : ℤ) - 1) * (∫ x, (-(N : ℝ)) * ψ (‖x - c‖ ^ 2) -
        2 * deriv ψ (‖x - c‖ ^ 2) * ‖x - c‖ ^ 2 ∂(weight M)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [hψ']
    dsimp only [normalizedMassDerivativeIntegrand, radialCutoffArgument, ψ]
    ring
  rw [heq]
  exact mul_nonneg (zpow_nonneg hρ'.le _) hscale

end Schauder.Analyticity
