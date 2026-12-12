import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySmoothHolderHeight

/-! # The normal section represented by a compatible Hölder height -/

namespace Schauder.Analyticity

open Set TauCeti
open scoped NNReal

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- Read a compatible tuple of chart heights as a single section of the normal bundle. -/
noncomputable def holderHeightSection (C : AnnularChartCover A)
    (W : linkNormalHolderHeightSpace C α) : NormalSection Γ :=
  (linkNormalHolderHeightSpace_existsUnique_section C W).exists.choose

theorem holderHeightSection_apply (C : AnnularChartCover A) (W : linkNormalHolderHeightSpace C α)
    (j : Fin C.count) (q : C.heightChartOpens j) :
    (holderHeightSection C W (A.param (C.index j) q)).val = W.val j q :=
  (linkNormalHolderHeightSpace_existsUnique_section C W).exists.choose_spec j q

theorem holderHeightSection_eq_of_represents (C : AnnularChartCover A)
    (W : linkNormalHolderHeightSpace C α) (v : NormalSection Γ)
    (hv : ∀ j (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = W.val j q) :
    holderHeightSection C W = v :=
  (linkNormalHolderHeightSpace_existsUnique_section C W).unique (holderHeightSection_apply C W) hv

theorem holderHeightSection_injective (C : AnnularChartCover A) :
    Function.Injective (holderHeightSection (α := α) C) := by
  intro U V h
  apply Subtype.ext
  funext j
  apply CkHolderSpaceOn.ext
  intro p
  rw [← holderHeightSection_apply C U, ← holderHeightSection_apply C V, h]

theorem holderHeightSection_smoothLinkHolderHeight (C : AnnularChartCover A)
    (hα : α ≤ 1) (v : SmoothNormalSection A) :
    holderHeightSection C (smoothLinkHolderHeight C hα v) = v.val :=
  holderHeightSection_eq_of_represents C _ _ fun j q =>
    (smoothLinkHolderHeight_apply C hα v j q).symm

end Schauder.Analyticity
