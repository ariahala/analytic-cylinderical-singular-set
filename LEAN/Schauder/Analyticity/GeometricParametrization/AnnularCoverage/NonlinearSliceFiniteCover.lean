import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sigma
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Compactness.Compact

/-! # A common bound on finite subcovers of compact sets -/

namespace Schauder.Analyticity

open Set

/-- A finite family of compact cores admits finite subcovers with a single
positive lower bound on the tolerances of their selected neighborhoods. -/
theorem exists_indexed_finset_subcover_with_le {ι X : Type*} [Fintype ι]
    [TopologicalSpace X] (K : ι → Set X) (hK : ∀ i, IsCompact (K i))
    (U : ∀ i, K i → Set X) (hU : ∀ i x, IsOpen (U i x))
    (hSelf : ∀ i (x : K i), x.val ∈ U i x)
    (bound : ∀ i, K i → ℝ) (hbound : ∀ i x, 0 < bound i x) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ P : ∀ i, Finset (K i),
      (∀ i, K i ⊆ ⋃ x ∈ P i, U i x) ∧ ∀ i x, x ∈ P i → ε ≤ bound i x := by
  classical
  have hCover (i : ι) : K i ⊆ ⋃ x : K i, U i x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hSelf i ⟨x, hx⟩⟩
  choose P hP using fun i => (hK i).elim_finite_subcover (U i) (hU i) (hCover i)
  let selected := Finset.univ.sigma P
  let tolerances : Finset ℝ := insert 1 (selected.image fun x => bound x.1 x.2)
  have hNonempty : tolerances.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε := tolerances.min' hNonempty
  have hε : 0 < ε := by
    have hMem : ε ∈ tolerances := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hMem with hOne | hImage
    · rw [hOne]
      exact zero_lt_one
    · obtain ⟨x, _, hEq⟩ := Finset.mem_image.mp hImage
      exact hEq ▸ hbound x.1 x.2
  refine ⟨ε, hε, P, hP, fun i x hx => Finset.min'_le tolerances _ ?_⟩
  have hMem : (⟨i, x⟩ : Σ i, K i) ∈ selected :=
    Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hx⟩
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hMem)

end Schauder.Analyticity
