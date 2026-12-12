import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkNormalHolderChartSpaces
import TauCeti.Analysis.Holder.MeanValue

/-! # Smooth sections lie in the chartwise Hölder height space -/

namespace Schauder.Analyticity

open Metric Set TauCeti
open scoped NNReal

noncomputable section
set_option maxHeartbeats 650000

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {α : ℝ≥0}

/-- A smooth normal section, written in the fixed finite chart cover, defines
an element of the chartwise `C^{2,α}` height space. -/
def smoothLinkHolderHeight (C : AnnularChartCover A) (hα : α ≤ 1)
    (v : SmoothNormalSection A) : linkNormalHolderHeightSpace C α := by
  classical
  let f (j : Fin C.count) (q : Vec l) :=
    ((v.val (A.param (C.index j) q)).val)
  let Ω (j : Fin C.count) := C.heightChartOpens j
  let K (j : Fin C.count) := closedBall (C.center j) (2 * C.radius j)
  have hKcompact (j : Fin C.count) : IsCompact (K j) := isCompact_closedBall _ _
  have hsource (j : Fin C.count) : K j ⊆ (A.param (C.index j)).source := (C.good j).2
  have hKconv (j : Fin C.count) : Convex ℝ (K j) := convex_closedBall _ _
  have hsub (j : Fin C.count) : (Ω j : Set (Vec l)) ⊆ K j := ball_subset_closedBall
  have hcont (j : Fin C.count) (m : ℕ) : ContDiffOn ℝ m (f j) (K j) := by
    dsimp [f]
    exact (v.property (C.index j) m).mono (hsource j)
  have hbdd (j : Fin C.count) : ∀ i ≤ 2,
      ∃ B, ∀ x : Ω j, ‖iteratedFDeriv ℝ i (f j) x‖ ≤ B := by
    intro i hi
    let D := fun x : Vec l => iteratedFDeriv ℝ i (f j) x
    have hDcont : ContinuousOn D (K j) := by
      intro x hx
      have hxs : x ∈ (A.param (C.index j)).source := hsource j hx
      have h := (v.property (C.index j) (i + 1)).contDiffAt
        ((A.param (C.index j)).open_source.mem_nhds hxs)
      simpa [D] using (h.continuousAt_iteratedFDeriv (k := i) (by exact_mod_cast Nat.le_succ i)).continuousWithinAt
    obtain ⟨B, hB⟩ := (hKcompact j).exists_bound_of_continuousOn hDcont
    refine ⟨B, fun x => ?_⟩
    exact hB x.val (hsub j x.property)
  have hholder (j : Fin C.count) :
      MemHolder α fun x : Ω j => iteratedFDeriv ℝ 2 (f j) x := by
    let D := fun x : Vec l => iteratedFDeriv ℝ 2 (f j) x
    have hD : ContDiffOn ℝ 1 D (K j) := by
      intro x hx
      have hxs : x ∈ (A.param (C.index j)).source := hsource j hx
      have h := (v.property (C.index j) 3).contDiffAt
        ((A.param (C.index j)).open_source.mem_nhds hxs)
      simpa [D] using (h.iteratedFDeriv_right (by norm_num)).contDiffWithinAt
    obtain ⟨L, hL⟩ := hD.exists_holderOnWith (hKconv j) (hKcompact j) hα
    exact (HolderOnWith.holderWith (hL.mono (hsub j))).memHolder
  let U : LinkHolderChartHeights C α := fun j =>
    CkHolderSpaceOn.ofContDiffOn (f j) ((hcont j 2).mono (hsub j)) (hbdd j) (hholder j)
  refine ⟨U, ?_⟩
  change (∀ j (p : C.heightChartOpens j),
      U j p ∈ sphericalNormalFiber Γ (A.param (C.index j) p)) ∧
    ∀ i (p : C.heightChartOpens i) j (q : C.heightChartOpens j),
      A.param (C.index i) p = A.param (C.index j) q → U i p = U j q
  constructor
  · intro j p
    change ((v.val (A.param (C.index j) p)).val) ∈
      sphericalNormalFiber Γ (A.param (C.index j) p)
    exact (v.val (A.param (C.index j) p)).property
  · intro i p j q hp
    change ((v.val (A.param (C.index i) p)).val) =
      ((v.val (A.param (C.index j) q)).val)
    exact congrArg (fun θ : Γ => (v.val θ).val) hp

theorem smoothLinkHolderHeight_apply (C : AnnularChartCover A) (hα : α ≤ 1)
    (v : SmoothNormalSection A) (j : Fin C.count) (p : C.heightChartOpens j) :
    (smoothLinkHolderHeight C hα v).val j p =
      (v.val (A.param (C.index j) p)).val := by
  change CkHolderSpaceOn.ofContDiffOn _ _ _ _ _ = _
  exact CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _ _

end

end Schauder.Analyticity
