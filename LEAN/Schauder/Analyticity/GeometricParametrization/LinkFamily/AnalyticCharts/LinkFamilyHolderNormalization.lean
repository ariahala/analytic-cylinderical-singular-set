import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Schauder.Basic
import TauCeti.Analysis.Holder.Algebra
import TauCeti.Analysis.Normed.Algebra.SquareRoot

/-!
# Scalar normalization of spherical graphs in the Hölder norm

The inverse square root is analytic in the Hölder algebra near the constant
field one, and its values give the positive scalar normalization.
-/

namespace Schauder.Analyticity

open Filter TauCeti
open scoped InnerProductSpace NNReal Topology

noncomputable section

variable {X : Type*} [MetricSpace X] {α : ℝ≥0} {d : ℕ}

private def holderNormalGraphNormSq (V : HolderSpace α X (Vec d)) : HolderSpace α X ℝ :=
  1 + (innerSL ℝ (E := Vec d)).compHolder₂ V V

private def holderNormalGraphRoot (V : HolderSpace α X (Vec d)) : HolderSpace α X ℝ :=
  TauCeti.sqrtNearOne _ (holderNormalGraphNormSq V)

/-- The scalar factor of the unit-sphere normal graph, defined using the
inverse and the square root near one in the Hölder algebra. -/
def holderNormalGraphScale (V : HolderSpace α X (Vec d)) : HolderSpace α X ℝ :=
  Ring.inverse (holderNormalGraphRoot V)

private theorem holderNormalGraphNormSq_zero :
    holderNormalGraphNormSq (0 : HolderSpace α X (Vec d)) = 1 := by
  simp [holderNormalGraphNormSq]

private theorem holderNormalGraphRoot_zero :
    holderNormalGraphRoot (0 : HolderSpace α X (Vec d)) = 1 := by
  rw [holderNormalGraphRoot, holderNormalGraphNormSq_zero, TauCeti.sqrtNearOne_one]

@[simp]
theorem holderNormalGraphScale_zero :
    holderNormalGraphScale (0 : HolderSpace α X (Vec d)) = 1 := by
  rw [holderNormalGraphScale, holderNormalGraphRoot_zero, Ring.inverse_one]

private theorem analyticAt_holderNormalGraphNormSq_zero :
    AnalyticAt ℝ (holderNormalGraphNormSq (α := α) (X := X) (d := d)) 0 := by
  let B : HolderSpace α X (Vec d) →L[ℝ] HolderSpace α X (Vec d) →L[ℝ] HolderSpace α X ℝ :=
    (innerSL ℝ (E := Vec d)).compHolder₂
  have hId : AnalyticAt ℝ (id : HolderSpace α X (Vec d) → HolderSpace α X (Vec d)) 0 := analyticAt_id
  have hB : AnalyticAt ℝ (fun V => B V V) 0 :=
    (B.analyticAt_bilinear (0, 0)).comp₂ (f := id) (g := id) hId hId
  exact analyticAt_const.add hB

private theorem analyticAt_holderNormalGraphRoot_zero :
    AnalyticAt ℝ (holderNormalGraphRoot (α := α) (X := X) (d := d)) 0 :=
  (TauCeti.analyticAt_sqrtNearOne (A := HolderSpace α X ℝ)).comp_of_eq
    analyticAt_holderNormalGraphNormSq_zero holderNormalGraphNormSq_zero

/-- In the bounded Hölder norm, the scale of a spherical normal graph is
analytic at zero height. -/
theorem analyticAt_holderNormalGraphScale_zero :
    AnalyticAt ℝ (holderNormalGraphScale (α := α) (X := X) (d := d)) 0 := by
  have hInv : AnalyticAt ℝ (Ring.inverse : HolderSpace α X ℝ → HolderSpace α X ℝ) 1 :=
    analyticAt_inverse (𝕜 := ℝ) (1 : (HolderSpace α X ℝ)ˣ)
  exact hInv.comp_of_eq analyticAt_holderNormalGraphRoot_zero holderNormalGraphRoot_zero

set_option maxHeartbeats 600000 in
/-- For sufficiently small Hölder heights, the algebraic scale agrees at
every point with the positive inverse square root. -/
theorem eventually_holderNormalGraphScale_apply :
    ∀ᶠ V : HolderSpace α X (Vec d) in 𝓝 0, ∀ x : X,
      holderNormalGraphScale V x = (Real.sqrt (1 + ⟪V x, V x⟫_ℝ))⁻¹ := by
  have hNormSq : Tendsto (holderNormalGraphNormSq (α := α) (X := X) (d := d)) (𝓝 0) (𝓝 1) := by
    simpa only [holderNormalGraphNormSq_zero] using
      (analyticAt_holderNormalGraphNormSq_zero (α := α) (X := X) (d := d)).continuousAt.tendsto
  have hRoot : Tendsto (holderNormalGraphRoot (α := α) (X := X) (d := d)) (𝓝 0) (𝓝 1) := by
    simpa only [holderNormalGraphRoot_zero] using
      (analyticAt_holderNormalGraphRoot_zero (α := α) (X := X) (d := d)).continuousAt.tendsto
  have hBall : ∀ᶠ r : HolderSpace α X ℝ in 𝓝 1, r ∈ Metric.ball 1 1 :=
    Metric.ball_mem_nhds _ zero_lt_one
  filter_upwards [hNormSq.eventually (TauCeti.eventually_mul_self_sqrtNearOne (A := HolderSpace α X ℝ)),
    hRoot.eventually hBall] with V hSq hClose
  have hNear : ‖holderNormalGraphRoot V - 1‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hClose
  have hUnit : IsUnit (holderNormalGraphRoot V) := by
    have h : ‖1 - holderNormalGraphRoot V‖ < 1 := by rwa [norm_sub_rev]
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h
  intro x
  have hValNear : ‖holderNormalGraphRoot V x - 1‖ < 1 := by
    simpa only [HolderSpace.sub_apply, HolderSpace.one_apply] using
      ((holderNormalGraphRoot V - 1).norm_apply_le x).trans_lt hNear
  have hPos : 0 < holderNormalGraphRoot V x := by
    rw [Real.norm_eq_abs, abs_lt] at hValNear
    linarith only [hValNear.1]
  have hSq' : holderNormalGraphRoot V * holderNormalGraphRoot V = holderNormalGraphNormSq V := hSq
  have hValSq : holderNormalGraphRoot V x * holderNormalGraphRoot V x = 1 + ⟪V x, V x⟫_ℝ := by
    rw [← innerSL_apply_apply ℝ (V x) (V x)]
    simpa only [holderNormalGraphNormSq, HolderSpace.mul_apply, HolderSpace.add_apply,
      HolderSpace.one_apply, ContinuousLinearMap.compHolder₂_apply] using
      congrArg (fun f : HolderSpace α X ℝ => f x) hSq'
  have hVal : holderNormalGraphRoot V x = Real.sqrt (1 + ⟪V x, V x⟫_ℝ) := by
    rw [← hValSq, ← pow_two, Real.sqrt_sq hPos.le]
  let e : HolderSpace α X ℝ →+* ℝ := (HolderSpace.evalA x).toRingHom
  have he := hUnit.map_ringInverse e
  change (Ring.inverse (holderNormalGraphRoot V)) x = Ring.inverse (holderNormalGraphRoot V x) at he
  change (Ring.inverse (holderNormalGraphRoot V)) x = _
  rw [he, Ring.inverse_eq_inv, hVal]

end

end Schauder.Analyticity
