import Mathlib.Analysis.Calculus.MeanValue
import Schauder.Analyticity.Foundations.SharedAnalysis.AnalyticPowerSeriesDerivativeBound
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedHolder

/-! # Uniform differentiated bounds for a flat analytic Hölder substitution -/

namespace Schauder.Analyticity

open Metric TauCeti
open scoped ContDiff ENNReal NNReal

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A finite-dimensional or Banach-space analytic nonlinearity with vanishing
constant and linear terms induces analytic maps of bounded Hölder fields.
One radius and one pair of factorial constants work for every metric domain and
exponent. On that same ball the first derivative vanishes linearly in the
field norm. -/
theorem exists_uniform_holderSubstitution {f : E → F} (hf : AnalyticAt ℝ f 0)
    (h₀ : f 0 = 0) (h₁ : fderiv ℝ f 0 = 0) :
    ∃ r C L : ℝ, 0 < r ∧ 0 < C ∧ 0 < L ∧
      ∀ (α : ℝ≥0) (X : Type) [MetricSpace X],
        ∃ N : HolderSpace α X E → HolderSpace α X F,
          AnalyticOnNhd ℝ N (ball 0 r) ∧ N 0 = 0 ∧
          (∀ w ∈ ball 0 r, ∀ x, N w x = f (w x)) ∧
          (∀ w ∈ ball 0 r, ∀ j : ℕ,
            ‖iteratedFDeriv ℝ j N w‖ ≤ (j.factorial : ℝ) * (C * L ^ j)) ∧
          ∀ w ∈ ball 0 r, ‖fderiv ℝ N w‖ ≤ C * ‖w‖ := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨q, hq, hqR⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hp.r_pos
  have hqr : (q : ℝ≥0∞) < R := by simpa only [zero_add] using hqR
  have hq' : 0 < (q : ℝ) := hq
  obtain ⟨A, hA, hcoeff⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hq (hqr.trans_le hp.r_le)
  let B : ℝ := (q : ℝ)⁻¹
  have hB : 0 < B := inv_pos.mpr hq'
  have hpCoeff (j : ℕ) : ‖p j‖ ≤ A * B ^ j := by
    simpa only [B, inv_pow, div_eq_mul_inv] using hcoeff j
  let r := (q : ℝ) / 4
  let C₂ : ℝ := (Nat.factorial 2 : ℝ) * (2 * A * (2 * B) ^ 2)
  let C := max (2 * A) C₂
  have hr : 0 < r := by dsimp [r]; positivity
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2 * A) (le_max_left _ _)
  refine ⟨r, C, 2 * B, hr, hC, by positivity, ?_⟩
  intro α X instX
  let N := (holderSubstitutionSeries α X p).sum
  have hnear {w : HolderSpace α X E} (hw : w ∈ ball 0 r) :
      w ∈ eball 0 R ∧ B * ‖w‖ ≤ 1 / 4 := by
    have hw' : ‖w‖ < (q : ℝ) / 4 := mem_ball_zero_iff.mp hw
    constructor
    · apply mem_eball_zero_iff.mpr
      refine lt_trans (ENNReal.coe_lt_coe.mpr ?_) hqr
      change ‖w‖ < (q : ℝ)
      exact hw'.trans (by linarith only [hq'])
    · calc
        _ ≤ B * ((q : ℝ) / 4) := mul_le_mul_of_nonneg_left hw'.le hB.le
        _ = _ := by dsimp only [B]; field_simp [hq'.ne']
  have hN : AnalyticOnNhd ℝ N (ball 0 r) := fun _ hw =>
    analyticOnNhd_holderSubstitution α X hp _ (hnear hw).1
  have heval (w : HolderSpace α X E) (hw : w ∈ ball 0 r) (x : X) : N w x = f (w x) :=
    holderSubstitution_sum_apply α X hp (hnear hw).1 x
  have hzero : (0 : HolderSpace α X E) ∈ ball 0 r := mem_ball_self hr
  have hjet (w : HolderSpace α X E) (hw : w ∈ ball 0 r) (j : ℕ) :
      ‖iteratedFDeriv ℝ j N w‖ ≤ (j.factorial : ℝ) * (2 * A * (2 * B) ^ j) := by
    have h := norm_iteratedFDeriv_le_on_smaller_powerSeries_ball
      (hasFPowerSeriesOnBall_holderSubstitution α X hp) (mem_eball_zero_iff.mp (hnear hw).1)
      hA.le hB (fun i => (norm_holderSubstitutionSeries_le α X p i).trans (hpCoeff i))
      (hnear hw).2 j
    simpa only [zero_add] using h
  refine ⟨N, hN, ?_, heval, ?_, ?_⟩
  · apply HolderSpace.ext
    intro x
    simpa only [HolderSpace.zero_apply, h₀] using heval 0 hzero x
  · intro w hw j
    refine (hjet w hw j).trans ?_
    gcongr
    exact le_max_left _ _
  · intro w hw
    have hdiff (z : HolderSpace α X E) (hz : z ∈ ball 0 r) :
        DifferentiableAt ℝ (fderiv ℝ N) z :=
      (((hN z hz).contDiffAt (n := 2)).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hbound (z : HolderSpace α X E) (hz : z ∈ ball 0 r) :
        ‖fderiv ℝ (fderiv ℝ N) z‖ ≤ C := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact (hjet z hz 2).trans (le_max_right _ _)
    have hmv := (convex_ball (0 : HolderSpace α X E) r).norm_image_sub_le_of_norm_fderiv_le
      hdiff hbound hzero hw
    simpa only [N, fderiv_holderSubstitution_zero α X hp h₁, sub_zero] using hmv

end Schauder.Analyticity
