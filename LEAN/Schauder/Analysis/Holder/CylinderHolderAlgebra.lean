import Schauder.Analysis.Holder.CylinderHolderBound

namespace Schauder

open scoped ENNReal NNReal

/-- Finite cylinder supremum norm bounds every interior value. -/
theorem norm_le_toReal_cylSup {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {u : Point n → E} {R : ℝ} (hu : cylSup R u < ⊤)
    {p : Point n} (hp : p ∈ cylinder n R) :
    ‖u p‖ ≤ (cylSup R u).toReal := by
  have h : ENNReal.ofReal ‖u p‖ ≤ cylSup R u := le_iSup (fun q : cylinder n R => ENNReal.ofReal ‖u q.val‖) ⟨p, hp⟩
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono hu.ne h

/-- The cylinder Hölder norm is subadditive. -/
theorem cylHolder_add_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) (R : ℝ) (u v : Point n → E) :
    cylHolder α R (u + v) ≤ cylHolder α R u + cylHolder α R v := by
  let D := cylinder n R
  let T (w : Point n → E) (p q : D) :=
    ENNReal.ofReal (‖w p - w q‖ / jointDist p.val q.val ^ (α : ℝ))
  let S (w : Point n → E) := ⨆ p : D, ⨆ q : D, ⨆ (_ : p ≠ q), T w p q
  have hs : cylSup R (u + v) ≤ cylSup R u + cylSup R v := by
    apply iSup_le
    intro p
    change ENNReal.ofReal ‖u p + v p‖ ≤ cylSup R u + cylSup R v
    calc
      _ ≤ ENNReal.ofReal (‖u p‖ + ‖v p‖) :=
        ENNReal.ofReal_le_ofReal (norm_add_le _ _)
      _ ≤ _ := ENNReal.ofReal_add_le.trans
        (add_le_add (le_iSup (fun p : D => ENNReal.ofReal ‖u p‖) p)
          (le_iSup (fun p : D => ENNReal.ofReal ‖v p‖) p))
  have ht : S (u + v) ≤ S u + S v := by
    refine iSup_le fun p => iSup_le fun q => iSup_le fun hne => ?_
    have hnorm : ‖(u p + v p) - (u q + v q)‖ ≤ ‖u p - u q‖ + ‖v p - v q‖ := by
      rw [show (u p + v p) - (u q + v q) = (u p - u q) + (v p - v q) by abel]
      exact norm_add_le _ _
    have hdist : 0 ≤ jointDist p.val q.val := add_nonneg (abs_nonneg _) (norm_nonneg _)
    let t := jointDist p.val q.val ^ (α : ℝ)
    change ENNReal.ofReal (‖(u p + v p) - (u q + v q)‖ / t) ≤ _
    calc
      _ ≤ ENNReal.ofReal ((‖u p - u q‖ + ‖v p - v q‖) / t) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hnorm (Real.rpow_nonneg hdist _))
      _ = ENNReal.ofReal (‖u p - u q‖ / t + ‖v p - v q‖ / t) := by rw [add_div]
      _ ≤ T u p q + T v p q := ENNReal.ofReal_add_le
      _ ≤ S u + S v := add_le_add
        (le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hne le_rfl)))
        (le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hne le_rfl)))
  change cylSup R (u + v) + S (u + v) ≤
    (cylSup R u + S u) + (cylSup R v + S v)
  exact (add_le_add hs ht).trans_eq (by ac_rfl)

/-- Restricting the positive cylinder decreases the Hölder norm. -/
theorem cylHolder_mono_radius {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) {R S : ℝ} (hRS : R ≤ S) (u : Point n → E) :
    cylHolder α R u ≤ cylHolder α S u := by
  have hsub : cylinder n R ⊆ cylinder n S :=
    Set.prod_mono (Set.Ioo_subset_Ioo le_rfl hRS) (Metric.ball_subset_ball hRS)
  unfold cylHolder cylSup
  apply add_le_add
  · exact iSup_le fun p => le_iSup_of_le (⟨p, hsub p.property⟩ : cylinder n S) le_rfl
  · refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
    let P : cylinder n S := ⟨p, hsub p.property⟩
    let Q : cylinder n S := ⟨q, hsub q.property⟩
    have hPQ : P ≠ Q := fun h => hpq (Subtype.ext (congrArg (fun q : cylinder n S => q.val) h))
    exact le_iSup_of_le P (le_iSup_of_le Q (le_iSup_of_le hPQ le_rfl))

end Schauder
