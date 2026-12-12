import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! # A bounded inverse from a preconditioned derivative estimate -/

namespace Schauder.Analyticity

open ContinuousLinearMap

/-- If the model inverse preconditions a linear map to within one half of
the identity, the map is an equivalence with inverse norm at most twice
the model inverse norm. -/
theorem exists_continuousLinearEquiv_of_preconditioned_sub_id_le_half
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E →L[ℝ] F) (L : E ≃L[ℝ] F)
    (hclose : ‖L.symm.toContinuousLinearMap.comp D - ContinuousLinearMap.id ℝ E‖ ≤ (1 / 2 : ℝ)) :
    ∃ J : E ≃L[ℝ] F, J.toContinuousLinearMap = D ∧
      ‖J.symm.toContinuousLinearMap‖ ≤ 2 * ‖L.symm.toContinuousLinearMap‖ := by
  let T := L.symm.toContinuousLinearMap.comp D
  let C := (1 : E →L[ℝ] E) - T
  have hC : ‖C‖ < 1 := by
    change ‖(1 : E →L[ℝ] E) - T‖ < 1
    rw [norm_sub_rev]
    exact hclose.trans_lt (by norm_num)
  have hunit : IsUnit T := by
    have hu := IsUnit.one_sub_of_norm_lt_one hC
    change IsUnit ((1 : E →L[ℝ] E) - (1 - T)) at hu
    rwa [sub_sub_cancel] at hu
  obtain ⟨u, hu⟩ := hunit
  let P := ContinuousLinearEquiv.unitsEquiv ℝ E u
  let J := P.trans L
  have hJ : J.toContinuousLinearMap = D := by
    apply ContinuousLinearMap.ext
    intro x
    change L (P x) = D x
    have hP : P x = T x := by
      change ContinuousLinearEquiv.unitsEquiv ℝ E u x = T x
      rw [ContinuousLinearEquiv.unitsEquiv_apply, hu]
    rw [hP]
    exact L.apply_symm_apply (D x)
  refine ⟨J, hJ, opNorm_le_bound _ (mul_nonneg (by norm_num) (norm_nonneg _)) ?_⟩
  intro y
  let w := J.symm y
  have hDw : D w = y := by
    rw [← hJ]
    exact J.apply_symm_apply y
  have hTw : T w = L.symm y := by
    change L.symm (D w) = _
    rw [hDw]
  have hdiff : ‖(T - ContinuousLinearMap.id ℝ E) w‖ ≤ (1 / 2 : ℝ) * ‖w‖ :=
    ((T - ContinuousLinearMap.id ℝ E).le_opNorm w).trans (mul_le_mul_of_nonneg_right hclose (norm_nonneg w))
  have hw : ‖w‖ ≤ ‖L.symm y‖ + (1 / 2 : ℝ) * ‖w‖ := by
    calc
      ‖w‖ = ‖T w - (T - ContinuousLinearMap.id ℝ E) w‖ := by rw [sub_apply, ContinuousLinearMap.id_apply, sub_sub_cancel]
      _ ≤ ‖T w‖ + ‖(T - ContinuousLinearMap.id ℝ E) w‖ := norm_sub_le _ _
      _ ≤ ‖L.symm y‖ + (1 / 2 : ℝ) * ‖w‖ := by
        rw [hTw]
        exact add_le_add le_rfl hdiff
  change ‖w‖ ≤ (2 * ‖L.symm.toContinuousLinearMap‖) * ‖y‖
  calc
    ‖w‖ ≤ 2 * ‖L.symm y‖ := by linarith only [hw]
    _ ≤ 2 * (‖L.symm.toContinuousLinearMap‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left (L.symm.toContinuousLinearMap.le_opNorm y) (by norm_num)
    _ = _ := (mul_assoc ..).symm

end Schauder.Analyticity
