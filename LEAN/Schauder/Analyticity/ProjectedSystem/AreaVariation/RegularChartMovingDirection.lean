import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartEulerLagrange

/-! # The chart area Euler equation in moving ambient directions -/

namespace Schauder.Analyticity

open Set
open scoped ContDiff

variable {N D : ℕ}

/-- A linear map is the sum of its single-column variations. -/
theorem sum_chartCoordinateVariation (L : Vec N →L[ℝ] Vec D) :
    ∑ i, chartCoordinateVariation i (L (EuclideanSpace.single i 1)) = L := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.ext
  intro j
  simp [chartCoordinateVariation,EuclideanSpace.basisFun_apply,EuclideanSpace.proj,PiLp.single_apply]

/-- Contracting a divergence-free frame covector with a moving test direction
produces its full spatial derivative as the source of the new divergence. -/
theorem sum_chartPartial_movingDirection
    (P : Vec N → (Vec N →L[ℝ] Vec D) →L[ℝ] ℝ) (W : Vec N → Vec D) {x : Vec N}
    (hP : DifferentiableAt ℝ P x) (hW : DifferentiableAt ℝ W x)
    (hEL : ∀ w, ∑ i, chartPartial i (fun y => P y (chartCoordinateVariation i w)) x = 0) :
    ∑ i, chartPartial i (fun y => P y (chartCoordinateVariation i (W y))) x =
      P x (fderiv ℝ W x) := by
  let R (i : Fin N) := ContinuousLinearMap.smulRightL ℝ (Vec N) (Vec D) (EuclideanSpace.proj i)
  have hprod (i : Fin N) :
      chartPartial i (fun y => P y (chartCoordinateVariation i (W y))) x =
        P x (chartCoordinateVariation i (fderiv ℝ W x (EuclideanSpace.single i 1))) +
          chartPartial i (fun y => P y (chartCoordinateVariation i (W x))) x := by
    have hi := (R i).hasFDerivAt.comp x hW.hasFDerivAt
    have hmov := (hP.hasFDerivAt.clm_apply hi).fderiv
    have hfix := (hP.hasFDerivAt.clm_apply (hasFDerivAt_const (R i (W x)) x)).fderiv
    change fderiv ℝ (fun y => P y ((R i ∘ W) y)) x _ =
      P x (R i (fderiv ℝ W x _)) + fderiv ℝ (fun y => P y (R i (W x))) x _
    rw [hmov,hfix]
    simp
  simp_rw [hprod]
  rw [Finset.sum_add_distrib,hEL,add_zero,← map_sum,sum_chartCoordinateVariation]

end Schauder.Analyticity
