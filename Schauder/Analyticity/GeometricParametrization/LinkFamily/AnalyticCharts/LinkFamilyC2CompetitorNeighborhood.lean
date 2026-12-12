import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison

/-! # A chart-indexed C² neighborhood of competing normal sections -/

namespace Schauder.Analyticity

open Metric Set

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Group the doubled closed balls of a finite cover by their atlas chart.
The interiors still cover the link, including when a chart occurs several times. -/
theorem AnnularChartCover.exists_compact_cores_containing_doubled_balls (C : AnnularChartCover A) :
    ∃ K : Fin A.count → Set (Vec l),
      (∀ i, IsCompact (K i) ∧ K i ⊆ (A.param i).source) ∧
      (∀ θ : Γ, ∃ i, θ ∈ (A.param i) '' interior (K i)) ∧
      ∀ j, closedBall (C.center j) (2 * C.radius j) ⊆ K (C.index j) := by
  let K (i : Fin A.count) := ⋃ j : {j : Fin C.count // C.index j = i},
    closedBall (C.center j.val) (2 * C.radius j.val)
  have hsub (j : Fin C.count) : closedBall (C.center j) (2 * C.radius j) ⊆ K (C.index j) :=
    subset_iUnion_of_subset ⟨j, rfl⟩ Subset.rfl
  refine ⟨K, fun i => ⟨isCompact_iUnion (fun j => isCompact_closedBall _ _), ?_⟩, ?_, hsub⟩
  · apply iUnion_subset
    intro j
    simpa only [j.property] using (C.good j.val).2
  · intro θ
    obtain ⟨j, x, hx, hθ⟩ := C.covers θ
    have hball : ball (C.center j) (C.radius j) ⊆ K (C.index j) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith only [(C.good j).1]))).trans
        (hsub j)
    exact ⟨C.index j, x, (interior_maximal hball isOpen_ball) hx, hθ⟩

end Schauder.Analyticity
