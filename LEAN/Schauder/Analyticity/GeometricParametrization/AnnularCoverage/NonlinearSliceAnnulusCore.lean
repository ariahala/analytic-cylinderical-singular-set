import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersection

/-! Compact chart cores and the parameter distance for the nonlinear slice. -/

namespace Schauder.Analyticity

open Metric Set

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- A closed radial interval, angular chart core, and closed spine ball. -/
noncomputable def unitAnnulusClosedChartCore (C : AnnularChartCover A) (j : Fin C.count)
    (rMin rMax baseRadius : ℝ) : Set (ℝ × Vec l × Vec n) :=
  Icc rMin rMax ×ˢ (closedBall (C.center j) (C.radius j) ×ˢ closedBall (0 : Vec n) baseRadius)

theorem isCompact_unitAnnulusClosedChartCore (C : AnnularChartCover A) (j : Fin C.count)
    (rMin rMax baseRadius : ℝ) :
    IsCompact (unitAnnulusClosedChartCore (n := n) C j rMin rMax baseRadius) :=
  isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

/-- The angular core lies in the chart source and a positive lower bound
keeps the radial coordinate away from the spine. -/
theorem unitAnnulusClosedChartCore_pos_source (C : AnnularChartCover A) (j : Fin C.count)
    {rMin rMax baseRadius : ℝ} (hrMin : 0 < rMin) {u : ℝ × Vec l × Vec n}
    (hu : u ∈ unitAnnulusClosedChartCore C j rMin rMax baseRadius) :
    0 < u.1 ∧ u.2.1 ∈ (A.param (C.index j)).source := by
  change u.1 ∈ Icc rMin rMax ∧ u.2.1 ∈ closedBall (C.center j) (C.radius j) ∧
    u.2.2 ∈ closedBall (0 : Vec n) baseRadius at hu
  exact ⟨hrMin.trans_le hu.1.1, (C.good j).2 (closedBall_subset_closedBall
    (by linarith only [(C.good j).1]) hu.2.1)⟩

/-- At fixed angle, radius, and spine point, only the translation and
link-label coordinates contribute to the product distance. -/
theorem unitAnnulusSliceParameters_dist_model {B : Type*} [NormedAddCommGroup B]
    (a : Vec d) (b : B) (p : Vec l) (r : ℝ) (y : Vec n) :
    dist ((a, (b, p), r, y) : UnitAnnulusSliceParameters B l d n)
      (0, (0, p), r, y) = max ‖a‖ ‖b‖ := by
  simp only [Prod.dist_eq, dist_self, dist_zero_right, max_eq_left (norm_nonneg b)]

end Schauder.Analyticity
