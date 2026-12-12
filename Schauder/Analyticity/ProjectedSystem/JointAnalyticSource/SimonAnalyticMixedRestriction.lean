import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Factorial derivative estimates on linear subspaces -/

namespace Schauder.Analyticity

open Metric Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restricting an analytic map to a linear subspace preserves its radius, its factorial
derivative bounds and its linear bound on the first derivative. -/
theorem analyticOnNhd_submodule_restriction (S : Submodule ℝ E) {N : E → F} {r C L : ℝ}
    (ha : AnalyticOnNhd ℝ N (ball 0 r))
    (hj : ∀ w ∈ ball 0 r, ∀ j : ℕ, ‖iteratedFDeriv ℝ j N w‖ ≤ (j.factorial : ℝ) * (C * L ^ j))
    (hd : ∀ w ∈ ball 0 r, ‖fderiv ℝ N w‖ ≤ C * ‖w‖) :
    AnalyticOnNhd ℝ (N ∘ S.subtypeL) (ball 0 r) ∧
      (∀ w ∈ ball 0 r, ∀ j : ℕ, ‖iteratedFDeriv ℝ j (N ∘ S.subtypeL) w‖ ≤
        (j.factorial : ℝ) * (C * L ^ j)) ∧
      ∀ w ∈ ball 0 r, ‖fderiv ℝ (N ∘ S.subtypeL) w‖ ≤ C * ‖w‖ := by
  let B := ball (0 : E) r
  let P := S.subtypeL
  have hB : IsOpen B := isOpen_ball
  have hP : IsOpen (P ⁻¹' B) := hB.preimage P.continuous
  have mem (w : S) (hw : w ∈ ball 0 r) : P w ∈ B :=
    mem_ball_zero_iff.mpr (mem_ball_zero_iff.mp hw)
  refine ⟨fun w hw => (ha _ (mem w hw)).comp (P.analyticAt w),?_,?_⟩
  · intro w hw j
    have h := P.iteratedFDerivWithin_comp_right (ha.contDiffOn (n := j) hB.uniqueDiffOn)
      hB.uniqueDiffOn hP.uniqueDiffOn (mem w hw) (i := j) le_rfl
    rw [iteratedFDerivWithin_of_isOpen j hP (mem w hw),
      iteratedFDerivWithin_of_isOpen j hB (mem w hw)] at h
    rw [h]
    exact ((iteratedFDeriv ℝ j N (P w)).norm_compContinuous_linearIsometry_le
      (fun _ => S.subtypeₗᵢ)).trans (hj _ (mem w hw) j)
  · intro w hw
    rw [((ha _ (mem w hw)).differentiableAt.hasFDerivAt.comp w P.hasFDerivAt).fderiv]
    calc
      _ ≤ ‖fderiv ℝ N (P w)‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ N (P w)‖ * 1 := mul_le_mul_of_nonneg_left S.norm_subtypeL_le (norm_nonneg _)
      _ ≤ C * ‖w‖ := by
        rw [mul_one]
        exact (hd _ (mem w hw)).trans_eq (congrArg (C * ·) (S.subtypeₗᵢ.norm_map w))

end Schauder.Analyticity
