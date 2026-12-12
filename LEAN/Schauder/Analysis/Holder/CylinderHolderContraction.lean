import Schauder.Analysis.Holder.CylinderHolderAlgebra

namespace Schauder

open scoped ENNReal NNReal

/-- A bounded target map changes the cylinder Hölder norm by at most its bound. -/
theorem cylHolder_comp_clm_le {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {B : ℝ≥0} (hA : ‖A‖ ≤ B) (α : ℝ≥0) (R : ℝ)
    (u : Point n → E) : cylHolder α R (A ∘ u) ≤ (B : ℝ≥0∞) * cylHolder α R u := by
  unfold cylHolder cylSup
  rw [mul_add]
  simp only [ENNReal.mul_iSup]
  refine add_le_add ?_ ?_
  · refine iSup_le fun p => le_iSup_of_le p ?_
    calc
      _ ≤ ENNReal.ofReal ((B : ℝ) * ‖u p‖) :=
        ENNReal.ofReal_le_ofReal (A.le_of_opNorm_le hA (u p))
      _ = _ := by rw [ENNReal.ofReal_mul B.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
    have hdist : 0 ≤ jointDist p.val q.val :=
      add_nonneg (abs_nonneg _) (norm_nonneg _)
    let d := jointDist p.val q.val ^ (α : ℝ)
    refine le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hpq ?_))
    change ENNReal.ofReal (‖A (u p) - A (u q)‖ / d) ≤ _
    rw [← map_sub]
    calc
      _ ≤ ENNReal.ofReal (((B : ℝ) * ‖u p - u q‖) / d) := ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (A.le_of_opNorm_le hA (u p - u q)) (Real.rpow_nonneg hdist _))
      _ = _ := by
        rw [mul_div_assoc, ENNReal.ofReal_mul B.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- A continuous linear contraction does not increase the cylinder Hölder norm. -/
theorem cylHolder_comp_contraction_le {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (hA : ‖A‖ ≤ 1) (α : ℝ≥0) (R : ℝ)
    (u : Point n → E) : cylHolder α R (A ∘ u) ≤ cylHolder α R u := by
  simpa only [ENNReal.coe_one, one_mul] using
    cylHolder_comp_clm_le A (B := 1) (by simpa only [NNReal.coe_one] using hA) α R u

end Schauder
