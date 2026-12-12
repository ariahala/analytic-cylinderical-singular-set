import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-! # Quantitative inversion of the two annular gauge moments -/

namespace Schauder.Analyticity

open Function Metric Set
open scoped NNReal

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A fixed model inverse and a derivative error bounded by a contraction
constant give one zero in the closed trial ball. The normalized residual
at the center bounds the norm of the zero. -/
theorem exists_unique_unitAnnulusGaugeZero_of_preconditioned_derivative
    (M : E → F) (D : E → E →L[ℝ] F) (L : E ≃L[ℝ] F)
    {r : ℝ} (hr : 0 ≤ r) {q : ℝ≥0} (hq : q < 1)
    (hM : ∀ x ∈ closedBall (0 : E) r, HasFDerivAt M (D x) x)
    (hCenter : ‖L.symm (M 0)‖ ≤ (1 - (q : ℝ)) * r)
    (hClose : ∀ x ∈ closedBall (0 : E) r,
      ‖L.symm.toContinuousLinearMap.comp (D x) - ContinuousLinearMap.id ℝ E‖ ≤ (q : ℝ)) :
    ∃ z ∈ closedBall (0 : E) r, M z = 0 ∧
      ‖z‖ ≤ ‖L.symm (M 0)‖ / (1 - (q : ℝ)) ∧
      ∀ w ∈ closedBall (0 : E) r, M w = 0 → w = z := by
  let B := closedBall (0 : E) r
  let T (x : E) := x - L.symm (M x)
  have h0 : (0 : E) ∈ B := mem_closedBall_self hr
  have hT (x : E) (hx : x ∈ B) :
      HasFDerivWithinAt T
        (ContinuousLinearMap.id ℝ E - L.symm.toContinuousLinearMap.comp (D x)) B x :=
    ((hasFDerivAt_id x).sub (L.symm.toContinuousLinearMap.hasFDerivAt.comp x (hM x hx))).hasFDerivWithinAt
  have hTerm (x : E) (hx : x ∈ B) :
      ‖ContinuousLinearMap.id ℝ E - L.symm.toContinuousLinearMap.comp (D x)‖ ≤ (q : ℝ) :=
    (norm_sub_rev _ _).trans_le (hClose x hx)
  have hLip (x y : E) (hx : x ∈ B) (hy : y ∈ B) :
      ‖T x - T y‖ ≤ (q : ℝ) * ‖x - y‖ :=
    (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le hT hTerm hy hx
  have hT0 : ‖T 0‖ = ‖L.symm (M 0)‖ := by
    change ‖(0 : E) - L.symm (M 0)‖ = _
    rw [zero_sub, norm_neg]
  have hMaps : MapsTo T B B := by
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖T x‖ = ‖(T x - T 0) + T 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖T x - T 0‖ + ‖T 0‖ := norm_add_le _ _
      _ ≤ (q : ℝ) * ‖x‖ + ‖L.symm (M 0)‖ := by
        rw [hT0]
        exact add_le_add (by simpa only [sub_zero] using hLip x 0 hx h0) le_rfl
      _ ≤ (q : ℝ) * r + (1 - (q : ℝ)) * r :=
        add_le_add (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) q.coe_nonneg) hCenter
      _ = r := by ring
  let Tsub := hMaps.restrict T B B
  have hContract : ContractingWith q Tsub := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (T x.val) (T y.val) ≤ (q : ℝ) * dist x.val y.val
    simpa only [dist_eq_norm] using hLip x.val y.val x.property y.property
  let origin : B := ⟨0, h0⟩
  let : Nonempty B := ⟨origin⟩
  let : CompleteSpace B := isClosed_closedBall.isComplete.completeSpace_coe
  let z : B := ContractingWith.fixedPoint Tsub hContract
  have hz : IsFixedPt Tsub z := hContract.fixedPoint_isFixedPt
  have hNorm := hContract.dist_fixedPoint_le origin
  change dist (0 : E) z.val ≤ dist (0 : E) (T 0) / (1 - (q : ℝ)) at hNorm
  have hResidual : L.symm (M z.val) = 0 :=
    sub_eq_self.mp (congrArg Subtype.val hz.eq)
  refine ⟨z.val, z.property, L.symm.injective (hResidual.trans L.symm.map_zero.symm),
    ?_, ?_⟩
  · simpa only [dist_zero_left, hT0] using hNorm
  · intro w hw hMw
    let w' : B := ⟨w, hw⟩
    have hwfix : IsFixedPt Tsub w' := by
      apply Subtype.ext
      change w - L.symm (M w) = w
      rw [hMw, map_zero, sub_zero]
    exact congrArg Subtype.val (hContract.fixedPoint_unique' hwfix hz)

end Schauder.Analyticity
