import Schauder.PDE.Radial.Flux.RadialFluxWeakSlice
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter MeasureTheory Set
open scoped Topology

namespace Schauder

/-- The radial Green integrand is the derivative of a weighted Wronskian
whose two endpoint values vanish. -/
theorem integral_weighted_radial_green_slice_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (hk : 2 ≤ k) (R : ℝ) (hR : 0 < R)
    (u : ℝ → E) (hu : ContDiffOn ℝ 2 u (Ioo 0 R))
    (hub : ∃ M : ℝ, ∀ r ∈ Ioo 0 R, ‖u r‖ ≤ M ∧ ‖deriv u r‖ ≤ M)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hvanish : ∃ a : ℝ, 0 < a ∧ a < R ∧ ∀ r ∈ Ioo a R, φ r = 0) :
    let w : ℝ → ℝ := fun r => r ^ (k - 1)
    let d : ℝ → ℝ := fun r => ((k - 1 : ℕ) : ℝ) * r ^ (k - 2)
    let H : ℝ → E := fun r =>
      w r • (φ r • deriv (deriv u) r - deriv (deriv φ) r • u r) +
        d r • (φ r • deriv u r - deriv φ r • u r)
    IntervalIntegrable H volume 0 R → (∫ r in (0 : ℝ)..R, H r) = 0 := by
  classical
  intro w d H hH
  letI : CompleteSpace E := by
    first
    | infer_instance
    | exact FiniteDimensional.complete ℝ E
  obtain ⟨M₀, hM₀⟩ := hub
  obtain ⟨a, ha, haR, hφzero⟩ := hvanish
  let W₀ : ℝ → E := fun r => w r • (φ r • deriv u r - deriv φ r • u r)
  let W : ℝ → E := fun r => if r ∈ Ioo 0 R then W₀ r else 0
  have hW0 : W 0 = 0 := by
    have h : (0 : ℝ) ∉ Ioo 0 R := fun hr => (lt_irrefl 0) hr.1
    exact if_neg h
  have hWR : W R = 0 := by
    have h : R ∉ Ioo 0 R := fun hr => (lt_irrefl R) hr.2
    exact if_neg h

  -- Bound the Wronskian near the axis by a constant times the radial weight.
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbounded (r : ℝ) (hr : r ∈ Ioo 0 R) :
      ‖u r‖ ≤ M ∧ ‖deriv u r‖ ≤ M := by
    obtain ⟨h₁, h₂⟩ := hM₀ r hr
    exact ⟨h₁.trans (le_max_left _ _), h₂.trans (le_max_left _ _)⟩
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hnear (f : ℝ → ℝ) (hf : ContinuousAt f 0) :
      ∀ᶠ r in 𝓝 (0 : ℝ), ‖f r‖ ≤ ‖f 0‖ + 1 := by
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf 1 zero_lt_one
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
    have hd : dist (f r) (f 0) < 1 := hclose (Metric.mem_ball.mp hr)
    rw [dist_eq_norm] at hd
    calc
      ‖f r‖ = ‖(f r - f 0) + f 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖f r - f 0‖ + ‖f 0‖ := norm_add_le _ _
      _ ≤ ‖f 0‖ + 1 := by linarith only [hd]
  let C : ℝ := (‖φ 0‖ + 1) * M + (‖deriv φ 0‖ + 1) * M
  have hC : 0 ≤ C :=
    add_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) zero_le_one) hM)
      (mul_nonneg (add_nonneg (norm_nonneg _) zero_le_one) hM)
  let Q : ℝ → ℝ := fun r => ‖w r‖ * C
  have hbound : ∀ᶠ r in 𝓝 (0 : ℝ), ‖W r‖ ≤ Q r := by
    filter_upwards [hnear φ hφ.continuous.continuousAt,
      hnear (deriv φ) hφ'.continuousAt] with r hφr hφ'r
    by_cases hr : r ∈ Ioo 0 R
    · obtain ⟨hur, hu'r⟩ := hbounded r hr
      have hfirst : ‖φ r‖ * ‖deriv u r‖ ≤ (‖φ 0‖ + 1) * M :=
        mul_le_mul hφr hu'r (norm_nonneg _) (add_nonneg (norm_nonneg _) zero_le_one)
      have hsecond : ‖deriv φ r‖ * ‖u r‖ ≤ (‖deriv φ 0‖ + 1) * M :=
        mul_le_mul hφ'r hur (norm_nonneg _) (add_nonneg (norm_nonneg _) zero_le_one)
      have hinner : ‖φ r • deriv u r - deriv φ r • u r‖ ≤ C := by
        calc
          _ ≤ ‖φ r • deriv u r‖ + ‖deriv φ r • u r‖ := norm_sub_le _ _
          _ ≤ C := by
            rw [norm_smul, norm_smul]
            exact add_le_add hfirst hsecond
      rw [show W r = W₀ r from if_pos hr]
      change ‖w r • (φ r • deriv u r - deriv φ r • u r)‖ ≤ ‖w r‖ * C
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
    · rw [show W r = 0 from if_neg hr, norm_zero]
      exact mul_nonneg (norm_nonneg _) hC
  have hw0 : w 0 = 0 := zero_pow (by omega)
  have hQ0 : Q 0 = 0 := by simp only [Q, hw0, norm_zero, zero_mul]
  have hQ : Continuous Q := ((continuous_id.pow (k - 1)).norm).mul continuous_const
  have hWat0 : ContinuousAt W 0 := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hsmall := Metric.tendsto_nhds.1 (hQ.continuousAt (x := (0 : ℝ))) ε hε
    filter_upwards [hbound, hsmall] with r hr hsmallr
    rw [hW0, dist_zero_right]
    rw [hQ0, dist_zero_right] at hsmallr
    exact hr.trans_lt ((le_abs_self (Q r)).trans_lt (by
      simpa only [Real.norm_eq_abs] using hsmallr))

  -- Both the test function and its derivative vanish on the outer collar.
  have hφ'zero (r : ℝ) (hr : r ∈ Ioo a R) : deriv φ r = 0 := by
    have heq : φ =ᶠ[𝓝 r] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
      exact hφzero t ht
    have hconst := hasDerivAt_const r (0 : ℝ)
    have hzero : HasDerivAt φ 0 r := by
      first
      | exact hconst.congr_of_eventuallyEq heq
      | exact hconst.congr_of_eventuallyEq heq.symm
    exact hzero.deriv
  have hWatR : ContinuousAt W R := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [isOpen_Ioi.mem_nhds (show R ∈ Ioi a from haR)] with r hr
    have hzero : W r = 0 := by
      by_cases hi : r ∈ Ioo 0 R
      · have hc : r ∈ Ioo a R := ⟨hr, hi.2⟩
        simp only [W, if_pos hi, W₀, hφzero r hc, hφ'zero r hc,
          zero_smul, sub_zero, smul_zero]
      · exact if_neg hi
    simpa only [hzero, hWR, dist_self] using hε

  -- Differentiate in the interior, where the endpoint extension is inactive.
  have hpow : k - 1 - 1 = k - 2 := by omega
  have hWderiv (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt W (H r) r := by
    have hur : ContDiffAt ℝ 2 u r := hu.contDiffAt (isOpen_Ioo.mem_nhds hr)
    have hu'r : ContDiffAt ℝ 1 (deriv u) r := by
      first
      | exact hur.deriv (by norm_num)
      | exact (hur.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hdu := (hur.differentiableAt (by norm_num)).hasDerivAt
    have hddu := (hu'r.differentiableAt (by norm_num)).hasDerivAt
    have hφr : ContDiffAt ℝ 2 φ r := hφ.contDiffAt
    have hφ'r : ContDiffAt ℝ 1 (deriv φ) r := by
      first
      | exact hφr.deriv (by norm_num)
      | exact (hφr.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hdφ := (hφ.differentiable (by norm_num) r).hasDerivAt
    have hddφ := (hφ'r.differentiableAt (by norm_num)).hasDerivAt
    have hpointwise :
        (φ • deriv u - deriv φ • u) r = φ r • deriv u r - deriv φ r • u r := rfl
    have hraw : HasDerivAt W₀ (H r) r := by
      have h := (hasDerivAt_pow (k - 1) r).smul ((hdφ.smul hddu).sub (hddφ.smul hdu))
      convert h using 1 <;> first
      | rfl
      | simp only [H, w, d, hpow, hpointwise, smul_add, smul_sub]
        abel
    have heq : W =ᶠ[𝓝 r] W₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
      exact if_pos ht
    first
    | exact hraw.congr_of_eventuallyEq heq
    | exact hraw.congr_of_eventuallyEq heq.symm
  have hWcont : ContinuousOn W (Icc 0 R) := by
    intro r hr
    by_cases h0 : r = 0
    · subst r
      exact hWat0.continuousWithinAt
    by_cases hright : r = R
    · subst r
      exact hWatR.continuousWithinAt
    exact (hWderiv r ⟨lt_of_le_of_ne hr.1 (Ne.symm h0),
      lt_of_le_of_ne hr.2 hright⟩).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hWcont hWderiv hH,
    hWR, hW0, sub_zero]

end Schauder
