import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderSpaces

/-! # The section represented by a compatible higher Hölder field -/

namespace Schauder.Analyticity

open Metric
open scoped NNReal

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- Read a higher compatible field as an ambient normal section on the link. -/
noncomputable def linkNormalChartHolderSection (C : AnnularChartCover A)
    (hα : α ≤ 1) (m : ℕ) (u : linkNormalChartHolderSpace C m α) : NormalSection Γ :=
  (linkNormalHolderCurvatureSpace_existsUnique_section C
    (linkNormalChartHolderToCurvatureL C hα m u)).exists.choose

/-- The represented section agrees with the higher Hölder field at every
point on each doubled chart. -/
theorem linkNormalChartHolderSection_apply (C : AnnularChartCover A)
    (hα : α ≤ 1) (m : ℕ) (u : linkNormalChartHolderSpace C m α)
    (j : Fin C.count) (p : C.heightChartOpens j) :
    (linkNormalChartHolderSection C hα m u (A.param (C.index j) p)).val = u.val j p := by
  obtain ⟨i, q, hq, heq⟩ := C.covers (A.param (C.index j) p)
  let q' : C.curvatureChartCore i := ⟨q, ball_subset_closedBall hq⟩
  have he : A.param (C.index i) q' = A.param (C.index j) p := heq
  rw [← he]
  have h := (linkNormalHolderCurvatureSpace_existsUnique_section C
    (linkNormalChartHolderToCurvatureL C hα m u)).exists.choose_spec i q'
  have ho := ((mem_linkNormalChartHolderSpace C m u.val).1 u.property).2
  exact h.trans ((linkNormalChartHolderToCurvatureL_apply C hα m u i q').trans
    (ho i (C.coreToHeight i q') j p he))

end Schauder.Analyticity
