import Schauder.PDE.Radial.Coordinates.FlatCartesianChart
import Schauder.PDE.Radial.Cutoff.LogCutoffTest

open Set Filter MeasureTheory
open scoped NNReal Interval BigOperators

namespace Schauder

theorem norm_fderiv_flatRadialLogCutoff_le
    (k n : ℕ) (L : ℝ) (hL : 0 < L) (x : Vec (k + n)) :
    let split : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let χ : Vec k → ℝ := fun y => radialLogCutoff L ‖y‖
    ‖fderiv ℝ (fun y : Vec (k + n) => χ (split y).1) x‖ ≤
      ‖fderiv ℝ χ (split x).1‖ := by
  let split : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
  let χ : Vec k → ℝ := fun y => radialLogCutoff L ‖y‖
  let P : Vec (k + n) →L[ℝ] Vec k :=
    (ContinuousLinearMap.fst ℝ (Vec k) (Vec n)).comp split.toContinuousLinearMap
  have hP_apply (y : Vec (k + n)) : P y = (split y).1 := rfl
  have hP_bound (y : Vec (k + n)) : ‖P y‖ ≤ ‖y‖ := by
    have hsq : ‖P y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [hP_apply]
      have h := (finAddEquivProd_volume_and_norm k n).2 y
      dsimp [split] at h ⊢
      nlinarith [sq_nonneg ‖(EuclideanSpace.finAddEquivProd y).2‖]
    nlinarith [norm_nonneg (P y), norm_nonneg y]
  have hP_norm : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound (by norm_num : (0 : ℝ) ≤ 1)
    intro y
    simpa only [one_mul] using hP_bound y
  have hχ : ContDiff ℝ (↑(⊤ : ENat)) χ := contDiff_radialLogCutoff_norm k L hL
  have hcomp : HasFDerivAt (fun y : Vec (k + n) => χ (P y))
      ((fderiv ℝ χ (P x)).comp P) x := by
    exact ((hχ.differentiable (by simp) (P x)).hasFDerivAt).comp x P.hasFDerivAt
  change ‖fderiv ℝ (fun y : Vec (k + n) => χ (P y)) x‖ ≤ ‖fderiv ℝ χ (P x)‖
  rw [hcomp.fderiv]
  calc
    ‖(fderiv ℝ χ (P x)).comp P‖ ≤ ‖fderiv ℝ χ (P x)‖ * ‖P‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ χ (P x)‖ * 1 :=
      mul_le_mul_of_nonneg_left hP_norm (norm_nonneg _)
    _ = ‖fderiv ℝ χ (P x)‖ := by rw [mul_one]

end Schauder
