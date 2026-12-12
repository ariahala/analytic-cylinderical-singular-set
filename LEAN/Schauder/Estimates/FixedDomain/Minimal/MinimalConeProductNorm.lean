import Schauder.Analysis.Holder.CylinderHolderContraction
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! The cylinder Hölder norm of a pair in a Hilbert sum. -/

namespace Schauder

open scoped ENNReal NNReal

/-- The two component norms bound the cylinder Hölder norm of a pair. -/
theorem cylHolder_withLp_pair_le {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ≥0) (R : ℝ) (u : Point n → E) (v : Point n → F) :
    cylHolder α R (fun p => WithLp.toLp 2 (u p, v p)) ≤ cylHolder α R u + cylHolder α R v := by
  let W := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap
  let L : E →L[ℝ] WithLp 2 (E × F) := W.comp (ContinuousLinearMap.inl ℝ E F)
  let K : F →L[ℝ] WithLp 2 (E × F) := W.comp (ContinuousLinearMap.inr ℝ E F)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(WithLp.toLp 2 (x, (0 : F)))‖ ≤ 1 * ‖x‖
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖x‖ ^ 2 + ‖(0 : F)‖ ^ 2) ≤ 1 * ‖x‖
    simp [Real.sqrt_sq (norm_nonneg x)]
  have hK : ‖K‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖(WithLp.toLp 2 ((0 : E), y))‖ ≤ 1 * ‖y‖
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(0 : E)‖ ^ 2 + ‖y‖ ^ 2) ≤ 1 * ‖y‖
    simp [Real.sqrt_sq (norm_nonneg y)]
  have hsum : (fun p => WithLp.toLp 2 (u p, v p)) = (L ∘ u) + (K ∘ v) := by
    funext p
    change W (u p, v p) = W (u p, 0) + W (0, v p)
    rw [← map_add]
    simp
  rw [hsum]
  exact (cylHolder_add_le α R _ _).trans
    (add_le_add (cylHolder_comp_contraction_le L hL α R u)
      (cylHolder_comp_contraction_le K hK α R v))

end Schauder
