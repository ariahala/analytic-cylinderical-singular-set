import Schauder.Basic

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E]

open scoped ENNReal NNReal

/-- The cylinder Hölder norm controls the difference between two interior values. -/
theorem norm_sub_le_cylHolder_mul {n : ℕ} {α : ℝ≥0}
    {f : Point n → E} (_hα₀ : 0 < α) (_hα₁ : α < 1)
    (hf : cylHolder α 1 f < ⊤) {p q : Point n}
    (hp : p ∈ cylinder n 1) (hq : q ∈ cylinder n 1) :
    ‖f p - f q‖ ≤ (cylHolder α 1 f).toReal * (jointDist p q) ^ (α : ℝ) := by
  by_cases hpq : p = q
  · subst q
    rw [sub_self, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _)
  · have hdist : 0 < jointDist p q := by
      unfold jointDist
      by_cases hrad : p.1 = q.1
      · have htan : p.2 ≠ q.2 := fun h => hpq (Prod.ext hrad h)
        exact add_pos_of_nonneg_of_pos (abs_nonneg _)
          (norm_pos_iff.mpr (sub_ne_zero.mpr htan))
      · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr hrad))
          (norm_nonneg _)
    have hpow : 0 < (jointDist p q) ^ (α : ℝ) := Real.rpow_pos_of_pos hdist _
    let P : cylinder n 1 := ⟨p, hp⟩
    let Q : cylinder n 1 := ⟨q, hq⟩
    have hPQ : P ≠ Q := fun h => hpq (congrArg Subtype.val h)
    have hbound :
        ENNReal.ofReal (‖f p - f q‖ / (jointDist p q) ^ (α : ℝ)) ≤
          cylHolder α 1 f := by
      calc
        ENNReal.ofReal (‖f p - f q‖ / (jointDist p q) ^ (α : ℝ)) ≤
            (⨆ x : cylinder n 1, ⨆ y : cylinder n 1, ⨆ (_ : x ≠ y),
              ENNReal.ofReal
                (‖f x - f y‖ / (jointDist x.val y.val) ^ (α : ℝ))) :=
          le_iSup_of_le P (le_iSup_of_le Q (le_iSup_of_le hPQ le_rfl))
        _ ≤ cylHolder α 1 f := by
          unfold cylHolder
          exact le_add_of_nonneg_left zero_le
    have hreal := ENNReal.toReal_mono (ne_of_lt hf) hbound
    rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hpow.le)] at hreal
    exact (div_le_iff₀ hpow).mp hreal

end Schauder
