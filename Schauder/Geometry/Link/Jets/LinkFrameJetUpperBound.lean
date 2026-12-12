import Schauder.Geometry.Link.Sobolev.LinkSobolev

namespace Schauder

open scoped BigOperators

/-- Coordinate jets control the ambient-frame components at a fixed chart point. -/
theorem sum_norm_sq_linkFrameJet_le_chartJet {l d : ℕ} {Γ : Set (Vec d)}
    (x : Vec l → Γ) (u : NormalSection Γ) (j : ℕ) (p : Vec l) :
    (∑ a : Fin j → Fin d, ‖linkFrameJet x u j a p‖ ^ 2) ≤
      (∑ a : Fin j → Fin d, ∑ I : Fin j → Fin l,
        (∏ b : Fin j, projectedChartCoeff x p (I b) (a b)) ^ 2) *
      (∑ I : Fin j → Fin l, ‖linkChartJet x u j p I‖ ^ 2) := by
  classical
  have hnorm (a : Fin j → Fin d) :
      ‖linkFrameJet x u j a p‖ ≤
        ∑ I : Fin j → Fin l,
          |∏ b : Fin j, projectedChartCoeff x p (I b) (a b)| *
            ‖linkChartJet x u j p I‖ := by
    change ‖∑ I : Fin j → Fin l,
        (∏ b : Fin j, projectedChartCoeff x p (I b) (a b)) •
          linkChartJet x u j p I‖ ≤ _
    calc
      _ ≤ ∑ I : Fin j → Fin l,
          ‖(∏ b : Fin j, projectedChartCoeff x p (I b) (a b)) •
            linkChartJet x u j p I‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro I hI
        simp only [norm_smul, Real.norm_eq_abs]
  have hpoint (a : Fin j → Fin d) :
      ‖linkFrameJet x u j a p‖ ^ 2 ≤
        (∑ I : Fin j → Fin l,
          (∏ b : Fin j, projectedChartCoeff x p (I b) (a b)) ^ 2) *
          (∑ I : Fin j → Fin l, ‖linkChartJet x u j p I‖ ^ 2) := by
    have hsum_nonneg :
        0 ≤ ∑ I : Fin j → Fin l,
          |∏ b : Fin j, projectedChartCoeff x p (I b) (a b)| *
            ‖linkChartJet x u j p I‖ :=
      Finset.sum_nonneg fun I _ =>
        mul_nonneg (abs_nonneg _) (norm_nonneg _)
    calc
      _ ≤ (∑ I : Fin j → Fin l,
          |∏ b : Fin j, projectedChartCoeff x p (I b) (a b)| *
            ‖linkChartJet x u j p I‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hsum_nonneg).2 (hnorm a)
      _ ≤ (∑ I : Fin j → Fin l,
          |∏ b : Fin j, projectedChartCoeff x p (I b) (a b)| ^ 2) *
          (∑ I : Fin j → Fin l, ‖linkChartJet x u j p I‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by simp only [sq_abs]
  calc
    _ ≤ ∑ a : Fin j → Fin d,
        (∑ I : Fin j → Fin l,
          (∏ b : Fin j, projectedChartCoeff x p (I b) (a b)) ^ 2) *
          (∑ I : Fin j → Fin l, ‖linkChartJet x u j p I‖ ^ 2) :=
      Finset.sum_le_sum fun a _ => hpoint a
    _ = _ := by rw [Finset.sum_mul]

end Schauder
