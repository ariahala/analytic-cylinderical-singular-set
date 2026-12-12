import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeNormalizedData

/-! # Trial-ball margins for tangent cylinder gauges -/

namespace Schauder.Analyticity

open Metric

/-- The center residual and the preconditioned derivative bound put any gauge
zero in the smaller trial ball. -/
theorem norm_gaugeZero_le_trialMargin {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E → F) (L : E ≃L[ℝ] F) {R : ℝ} {z : E} (hz : z ∈ ball (0 : E) R)
    (hzero : M z = 0) (hCenter : ‖L.symm (M 0)‖ ≤ R / 16)
    (hClose : ∀ x ∈ ball (0 : E) R,
      ‖L.symm.toContinuousLinearMap.comp (fderiv ℝ M x) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 16) :
    ‖z‖ ≤ R / 8 := by
  have hR := (norm_nonneg z).trans_lt (mem_ball_zero_iff.mp hz)
  rcases subsingleton_or_nontrivial E with (_ | _)
  · rw [Subsingleton.elim z 0, norm_zero]
    positivity
  have hM (x : E) (hx : x ∈ ball (0 : E) R) : DifferentiableAt ℝ M x := by
    by_contra h
    have hId := hClose x hx
    rw [fderiv_zero_of_not_differentiableAt h, ContinuousLinearMap.comp_zero,
      zero_sub, norm_neg, ContinuousLinearMap.norm_id] at hId
    norm_num at hId
  let T (x : E) := x - L.symm (M x)
  have hT (x : E) (hx : x ∈ ball (0 : E) R) :
      HasFDerivWithinAt T
        (ContinuousLinearMap.id ℝ E - L.symm.toContinuousLinearMap.comp (fderiv ℝ M x))
        (ball (0 : E) R) x :=
    ((hasFDerivAt_id x).sub
      (L.symm.toContinuousLinearMap.hasFDerivAt.comp x (hM x hx).hasFDerivAt)).hasFDerivWithinAt
  have hTerm (x : E) (hx : x ∈ ball (0 : E) R) :
      ‖ContinuousLinearMap.id ℝ E - L.symm.toContinuousLinearMap.comp (fderiv ℝ M x)‖ ≤
        1 / 16 :=
    (norm_sub_rev _ _).trans_le (hClose x hx)
  have hLip := (convex_ball (0 : E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hT hTerm (mem_ball_self hR) hz
  change ‖z - L.symm (M z) - (0 - L.symm (M 0))‖ ≤ _ at hLip
  simp only [hzero, map_zero, sub_zero, zero_sub, sub_neg_eq_add] at hLip
  have hNorm : ‖z‖ ≤ ‖z + L.symm (M 0)‖ + ‖L.symm (M 0)‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (z + L.symm (M 0)) (L.symm (M 0))
  linarith only [hNorm, hLip, hCenter, hR]

/-- The recentered and dilated tangent cylinder gauge stays in the prescribed
trial ball throughout the normalized annulus. -/
theorem tangentCylinderTrial_mem_ball {n d : ℕ} {B : Type*} [NormedAddCommGroup B]
    (L : Vec n →L[ℝ] Vec d) {R : ℝ} (hR : 0 < R) (hL : ‖L‖ ≤ R / 2)
    {e : Point n} (he : e ∈ unitAnnulusNormalizedBase n)
    {t : Vec d × B} (ht : ‖t‖ ≤ R / 8) :
    (L e.2 + e.1 • t.1, t.2) ∈ ball (0 : Vec d × B) R := by
  have hr : 0 < e.1 := (by norm_num : 0 < (3 / 4 : ℝ)).trans he.1.1
  have hy : ‖e.2‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp he.2).le
  have ha : ‖t.1‖ ≤ R / 8 := (norm_fst_le t).trans ht
  have hb : ‖t.2‖ ≤ R / 8 := (norm_snd_le t).trans ht
  have hSpine : ‖L e.2‖ ≤ (R / 2) * (1 / 2) :=
    (L.le_opNorm _).trans (mul_le_mul hL hy (norm_nonneg _) (by positivity))
  have hCenter : ‖e.1 • t.1‖ ≤ (3 / 2) * (R / 8) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul he.1.2.le ha (norm_nonneg _) (by norm_num)
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
  refine ⟨(norm_add_le _ _).trans_lt ?_, ?_⟩
  · linarith only [hSpine, hCenter, hR]
  · linarith only [hb, hR]

end Schauder.Analyticity
