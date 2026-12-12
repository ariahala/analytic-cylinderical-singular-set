import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalization
import Schauder.Estimates.Superlinear.Interior.SuperlinearBaseChart

/-!
# Near-spine and interior domains for tangential localization
-/

namespace Schauder.Analyticity

open Metric Set

private theorem mem_spineRescale_image_cylinder {n : ℕ} (a : Vec n)
    {ρ r : ℝ} (hρ : 0 < ρ) {x : Point n}
    (hx₀ : 0 < x.1) (hx₁ : x.1 < ρ * r) (hx₂ : ‖x.2 - a‖ < ρ * r) :
    x ∈ spineRescale a ρ '' cylinder n r := by
  let w : Point n := (ρ⁻¹ * x.1, ρ⁻¹ • (x.2 - a))
  refine ⟨w, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact mul_pos (inv_pos.mpr hρ) hx₀
  · change ρ⁻¹ * x.1 < r
    rw [← div_eq_inv_mul]
    exact (div_lt_iff₀ hρ).mpr (by rwa [mul_comm])
  · change ρ⁻¹ • (x.2 - a) ∈ ball 0 r
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
      ← div_eq_inv_mul]
    exact (div_lt_iff₀ hρ).mpr (by rwa [mul_comm])
  · apply Prod.ext
    · change ρ * (ρ⁻¹ * x.1) = x.1
      rw [mul_inv_cancel_left₀ hρ.ne']
    · change a + ρ • (ρ⁻¹ • (x.2 - a)) = x.2
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_comm a, sub_add_cancel]

/-- Every close pair is in a common output domain for the near-spine
fixed-cylinder estimate or the off-spine Hilbert-ball estimate. In the
second case the input ball lies in the enlarged cylinder and its radial
coordinate remains comparable to the center radius. -/
theorem tangentialLocalization_close_pair_cover {n : ℕ} {R S : ℝ} (hRS : R < S)
    {p q : Point n} (hp : p ∈ cylinder n R) (hq : q ∈ cylinder n R)
    (hClose : jointDist p q ≤ (S - R) / 512) :
    let d := S - R
    let ρ := d / 16
    let c := (spineBaseChart n).symm p
    (p.1 < d / 8 ∧ ‖p.2‖ + d / 2 ≤ R + d / 2 ∧
      p ∈ spineRescale p.2 (d / 2) '' cylinder n (1 / 2) ∧
      q ∈ spineRescale p.2 (d / 2) '' cylinder n (1 / 2)) ∨
    (d / 8 ≤ p.1 ∧ ρ ≤ p.1 ∧
      c ∈ ball c (ρ * (1 / 16)) ∧ (spineBaseChart n).symm q ∈ ball c (ρ * (1 / 16)) ∧
      MapsTo (spineBaseChart n) (ball c (ρ * (1 / 8))) (cylinder n (R + d / 2)) ∧
      ∀ x ∈ ball c (ρ * (1 / 8)),
        p.1 / 2 ≤ (spineBaseChart n x).1 ∧ (spineBaseChart n x).1 ≤ 2 * p.1) := by
  intro d ρ c
  have hd : 0 < d := sub_pos.mpr hRS
  have hpNorm : ‖p.2‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hp.2
  by_cases hNear : p.1 < d / 8
  · left
    have hFit : ‖p.2‖ + d / 2 ≤ R + d / 2 := by gcongr
    have hRad : |p.1 - q.1| ≤ d / 512 :=
      (le_add_of_nonneg_right (norm_nonneg (p.2 - q.2))).trans hClose
    have hAx : ‖q.2 - p.2‖ ≤ d / 512 := by
      rw [norm_sub_rev]
      exact (le_add_of_nonneg_left (abs_nonneg (p.1 - q.1))).trans hClose
    refine ⟨hNear, hFit, ?_, ?_⟩
    · exact mem_spineRescale_image_cylinder p.2 (by positivity) hp.1.1
        (by linarith only [hNear, hd]) (by rw [sub_self, norm_zero]; positivity)
    · exact mem_spineRescale_image_cylinder p.2 (by positivity) hq.1.1
        (by linarith only [(abs_le.mp hRad).1, hNear, hd])
        (by linarith only [hAx, hd])
  · right
    have hFar : d / 8 ≤ p.1 := le_of_not_gt hNear
    have hρ : 0 < ρ := by positivity
    have hρp : ρ ≤ p.1 := by dsimp [ρ]; linarith only [hFar, hd]
    have hc : spineBaseChart n c = p := (spineBaseChart n).apply_symm_apply p
    have hqC : spineBaseChart n ((spineBaseChart n).symm q) = q :=
      (spineBaseChart n).apply_symm_apply q
    have hqBall : (spineBaseChart n).symm q ∈ ball c (ρ * (1 / 16)) := by
      rw [mem_ball, dist_comm]
      have h := spineBase_dist_le_jointDist c ((spineBaseChart n).symm q)
      rw [hc, hqC] at h
      exact h.trans_lt (hClose.trans_lt (by dsimp [ρ]; linarith only [hd]))
    refine ⟨hFar, hρp, mem_ball_self (by positivity), hqBall, ?_, ?_⟩
    all_goals
      intro x hx
      have hJ := jointDist_spineBase_le x c
      rw [hc] at hJ
      have hxD : dist x c < ρ * (1 / 8) := mem_ball.mp hx
      have hJsmall : jointDist (spineBaseChart n x) p < d / 64 := by
        dsimp [ρ] at hxD
        linarith only [hJ, hxD]
      have hx₁ : |(spineBaseChart n x).1 - p.1| ≤ d / 64 :=
        (le_add_of_nonneg_right (norm_nonneg ((spineBaseChart n x).2 - p.2))).trans hJsmall.le
    · have hx₂ : ‖(spineBaseChart n x).2 - p.2‖ ≤ d / 64 :=
        (le_add_of_nonneg_left (abs_nonneg ((spineBaseChart n x).1 - p.1))).trans hJsmall.le
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · linarith only [(abs_le.mp hx₁).1, hFar, hd]
      · linarith only [(abs_le.mp hx₁).2, hp.1.2, hd]
      · rw [mem_ball, dist_zero_right]
        have hT := norm_add_le ((spineBaseChart n x).2 - p.2) p.2
        rw [sub_add_cancel] at hT
        linarith only [hT, hx₂, hpNorm, hd]
    · exact ⟨by linarith only [(abs_le.mp hx₁).1, hFar, hd],
        by linarith only [(abs_le.mp hx₁).2, hFar, hd]⟩

/-- Input domains for the cover leave room for every kernel shift and
every difference-quotient shift. The kernel-shifted points already lie
in the cylinder where the differenced forcing is measured. -/
theorem tangentialLocalization_cover_shifts {n : ℕ} {R S : ℝ} (hRS : R < S) :
    let d := S - R
    ∀ {p : Point n}, p ∈ cylinder n (R + d / 2) →
      ∀ {a b : Vec n}, ‖a‖ ≤ d / 32 → ‖b‖ ≤ d / 8 →
        spineRescale a 1 p ∈ cylinder n (S - d / 4) ∧
        spineRescale b 1 (spineRescale a 1 p) ∈ cylinder n S := by
  intro d p hp a b ha hb
  have hd : 0 < d := sub_pos.mpr hRS
  have hdEq : d = S - R := rfl
  have haFit : ‖a‖ + 1 * (R + d / 2) ≤ S - d / 4 := by
    linarith only [ha, hd, hdEq]
  have hbFit : ‖b‖ + 1 * (S - d / 4) ≤ S := by
    linarith only [hb, hd]
  have haMem := mapsTo_spineRescale_cylinder a zero_lt_one haFit hp
  exact ⟨haMem, mapsTo_spineRescale_cylinder b zero_lt_one hbFit haMem⟩

end Schauder.Analyticity
