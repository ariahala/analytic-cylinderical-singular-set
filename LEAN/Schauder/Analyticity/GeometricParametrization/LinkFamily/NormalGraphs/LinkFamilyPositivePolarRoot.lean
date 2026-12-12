import Mathlib.Analysis.InnerProductSpace.Positive
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyPolarNormalTransport

/-! Positivity of the analytic square-root branch in a neighborhood of the identity. -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Metric TauCeti
open scoped InnerProductSpace Topology

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The binomial-series branch used in the polar formula is a positive
square root for self-adjoint operators sufficiently close to the identity. -/
theorem eventually_isPositive_sqrtNearOne :
    ∀ᶠ G : H →L[ℝ] H in 𝓝 1,
      IsSelfAdjoint G → (sqrtNearOne (H →L[ℝ] H) G).IsPositive := by
  let A := H →L[ℝ] H
  have hNear : ∀ᶠ G : A in 𝓝 1, ‖sqrtNearOne A G - 1‖ < 1 := by
    have ht : ContinuousAt (fun G : A => ‖sqrtNearOne A G - 1‖) 1 :=
      (continuousAt_sqrtNearOne.sub continuousAt_const).norm
    exact ht.tendsto.eventually (gt_mem_nhds (by simp))
  have hFix : ∀ᶠ G : A in 𝓝 1, IsSelfAdjoint G → IsSelfAdjoint (sqrtNearOne A G) :=
    eventually_sqrtNearOne_fixed (adj := star) continuous_star.continuousAt (fun _ _ => star_mul _ _)
  filter_upwards [hNear, hFix] with G hNorm hAdj hG
  let S := sqrtNearOne A G
  refine (ContinuousLinearMap.isPositive_iff' S).mpr ⟨hAdj hG, fun x => ?_⟩
  have hSNorm : ‖S - 1‖ ≤ (1 : ℝ) := hNorm.le
  have hOp : ‖(S - 1) x‖ ≤ ‖x‖ := calc
    ‖(S - 1) x‖ ≤ ‖S - 1‖ * ‖x‖ := (S - 1).le_opNorm x
    _ ≤ (1 : ℝ) * ‖x‖ := mul_le_mul_of_nonneg_right hSNorm (norm_nonneg x)
    _ = ‖x‖ := one_mul _
  have he : |⟪(S - 1) x, x⟫_ℝ| ≤ ‖x‖ ^ 2 := by
    have hh := (norm_inner_le_norm (𝕜 := ℝ) ((S - 1) x) x).trans
      (mul_le_mul_of_nonneg_right hOp (norm_nonneg x))
    simpa only [Real.norm_eq_abs, pow_two] using hh
  have hLower := (abs_le.mp he).1
  rw [sub_apply, one_apply_eq_self, inner_sub_left, real_inner_self_eq_norm_sq] at hLower
  linarith

end
end Schauder.Analyticity
