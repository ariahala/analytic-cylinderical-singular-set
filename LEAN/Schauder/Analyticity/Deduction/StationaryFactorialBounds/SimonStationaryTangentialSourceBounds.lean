import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedHolderBounds
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedCylinder
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialMixedNormDilation
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationRemainderData

/-! # Signed differences of a flat analytic substitution in the joint Hölder space -/

namespace Schauder.Analyticity

open Metric Set TauCeti
open scoped NNReal ENNReal

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {R S : ℝ} {α : ℝ≥0}

/-- A single application of the mean value bound in the Hölder space costs a factor
of the size of the two endpoint fields. The signed step may have either sign. -/
theorem norm_smul_sub_le_of_flat_linearization {Q : E → F} {r C b : ℝ}
    (ha : AnalyticOnNhd ℝ Q (ball 0 r)) (hC : 0 ≤ C)
    (hd : ∀ w ∈ ball 0 r, ‖fderiv ℝ Q w‖ ≤ C * ‖w‖)
    (hb : b < r) {u v : E} (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ b) (a : ℝ) :
    ‖a • (Q u - Q v)‖ ≤ C*b*‖a • (u-v)‖ := by
  have hsub := closedBall_subset_ball hb (x := (0:E))
  have bound := (convex_closedBall (0:E) b).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (ha w (hsub hw)).differentiableAt)
    (fun w hw => (hd w (hsub hw)).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hw) hC))
    (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  rw [norm_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left bound (norm_nonneg a)).trans_eq (by ring)

/-- The undifferenced value of the same substitution has a quadratic bound. -/
theorem exists_holder_comp_of_flat_linearization {f : E → F} (hα : 0 < α)
    (Q : HolderSpace α (JointCylinder n R) E → HolderSpace α (JointCylinder n R) F)
    {C r : ℝ} (hC : 0 ≤ C) (ha : AnalyticOnNhd ℝ Q (ball 0 r)) (hzero : Q 0 = 0)
    (he : ∀ w ∈ ball 0 r, ∀ p, Q w p = f (w p))
    (hd : ∀ w ∈ ball 0 r, ‖fderiv ℝ Q w‖ ≤ C * ‖w‖)
    {B : ℝ≥0} (hb : 2*(B:ℝ) < r) {u : Point n → E} (hu : cylHolder α R u ≤ B) :
    ∃ y : HolderSpace α (JointCylinder n R) F,
      (∀ p : JointCylinder n R, y p = f (u p.point)) ∧ ‖y‖ ≤ 4*C*(B:ℝ)^2 := by
  obtain ⟨w,hw,hwB⟩ := exists_jointCylinderHolder_of_bound hα u B hu
  have h := norm_smul_sub_le_of_flat_linearization ha hC hd hb hwB
    (v := 0) (by rw [norm_zero]; positivity) 1
  rw [hzero,sub_zero,sub_zero,one_smul,one_smul] at h
  exact ⟨Q w, fun p => (he w (mem_ball_zero_iff.mpr (hwB.trans_lt hb)) p).trans (congrArg f (hw p)),
    h.trans ((mul_le_mul_of_nonneg_left hwB (by positivity)).trans_eq (by ring))⟩

/-- Every shifted, unshifted and differenced representative is controlled separately
on the common cylinder, with constants independent of the signed increment. -/
theorem exists_tangentialHolderEndpoints (hα : 0 < α) (t : ℝ) (v : Vec n)
    (hfit : ‖t • v‖ + R ≤ S) (u : Point n → E) (B : ℝ≥0) (hu : cylHolder α S u ≤ B) :
    ∃ w z : HolderSpace α (JointCylinder n R) E,
      (∀ p : JointCylinder n R, w p = u (spineRescale (t • v) 1 p.point)) ∧
      (∀ p : JointCylinder n R, z p = u p.point) ∧ ‖w‖ ≤ 2*(B:ℝ) ∧ ‖z‖ ≤ 2*(B:ℝ) ∧
      ‖t⁻¹ • (w-z)‖ ≤ 2*(cylHolder α R (tangentialDiffQuot t v u)).toReal := by
  let T := spineRescale (t • v) 1
  have hRS : R ≤ S := (le_add_of_nonneg_left (norm_nonneg (t • v))).trans hfit
  have hTu : cylHolder α R (u ∘ T) ≤ B :=
    (cylHolder_spineRescale_le_of_fit α zero_lt_one le_rfl _ (by simpa only [one_mul] using hfit) u).trans hu
  obtain ⟨w,hw,hwB⟩ := exists_jointCylinderHolder_of_bound hα (u ∘ T) B hTu
  obtain ⟨z,hz,hzB⟩ := exists_jointCylinderHolder_of_bound hα u B ((cylHolder_mono_radius α hRS u).trans hu)
  let D := cylHolder α R (tangentialDiffQuot t v u)
  have hD : D < ⊤ := cylHolder_tangentialDiffQuot_lt_top α t v hfit (hu.trans_lt ENNReal.coe_lt_top)
  obtain ⟨d,hdval,hdB⟩ := exists_jointCylinderHolder_of_bound hα (tangentialDiffQuot t v u)
    D.toNNReal (le_of_eq (ENNReal.coe_toNNReal hD.ne).symm)
  have hdiff : t⁻¹ • (w - z) = d := by
    apply HolderSpace.ext
    intro p
    rw [HolderSpace.smul_apply, HolderSpace.sub_apply, hw, hz, hdval]
    rfl
  exact ⟨w,z,hw,hz,hwB,hzB,hdiff ▸ hdB⟩

/-- Shift and restrict on the smaller cylinder before applying the substitution.
This estimates the actual signed difference in terms of the Hölder norm of the
signed difference of its arguments, without a translation continuity hypothesis. -/
theorem exists_holder_tangentialDiffQuot_comp {f : E → F} (hα : 0 < α)
    (Q : HolderSpace α (JointCylinder n R) E → HolderSpace α (JointCylinder n R) F)
    {C r : ℝ} (hC : 0 ≤ C) (ha : AnalyticOnNhd ℝ Q (ball 0 r))
    (he : ∀ w ∈ ball 0 r, ∀ p, Q w p = f (w p))
    (hd : ∀ w ∈ ball 0 r, ‖fderiv ℝ Q w‖ ≤ C * ‖w‖)
    {B : ℝ≥0} (hb : 2*(B:ℝ) < r) {u : Point n → E} (hu : cylHolder α S u ≤ B)
    (t : ℝ) (v : Vec n) (hfit : ‖t • v‖ + R ≤ S) :
    ∃ y : HolderSpace α (JointCylinder n R) F,
      (∀ p : JointCylinder n R, y p = tangentialDiffQuot t v (f ∘ u) p.point) ∧
      ‖y‖ ≤ 4*C*(B:ℝ)*(cylHolder α R (tangentialDiffQuot t v u)).toReal := by
  obtain ⟨w,z,hw,hz,hwB,hzB,hD⟩ := exists_tangentialHolderEndpoints hα t v hfit u B hu
  refine ⟨t⁻¹ • (Q w - Q z), ?_, ?_⟩
  · intro p
    rw [HolderSpace.smul_apply, HolderSpace.sub_apply, he w (mem_ball_zero_iff.mpr (hwB.trans_lt hb)),
      he z (mem_ball_zero_iff.mpr (hzB.trans_lt hb)), hw, hz]
    rfl
  · have h := norm_smul_sub_le_of_flat_linearization ha hC hd hb hwB hzB t⁻¹
    exact h.trans ((mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq (by ring))

end Schauder.Analyticity
