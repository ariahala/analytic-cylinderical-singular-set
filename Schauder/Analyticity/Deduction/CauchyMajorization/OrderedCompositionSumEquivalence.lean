import Mathlib.Combinatorics.Enumerative.Composition
import Schauder.Analyticity.Deduction.CauchyMajorization.CauchyMajorant

/-! # The scalar recurrence as a sum over fixed-length compositions -/

namespace Schauder.Analyticity

open scoped BigOperators

private theorem prod_composition_blocksFun (a : ℕ → ℝ) {m : ℕ} (c : Composition m) :
    (∏ i, a (c.blocksFun i)) = (c.blocks.map a).prod := by
  rw [← List.prod_ofFn, List.ofFn_comp', c.ofFn_blocksFun]

private def prependComposition {m : ℕ} (j : Fin (m - 1))
    (c : Composition (m - (j.val + 1))) : Composition m where
  blocks := (j.val + 1) :: c.blocks
  blocks_pos := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Nat.succ_pos _
    · exact c.blocks_pos hi
  blocks_sum := by
    rw [List.sum_cons, c.blocks_sum]
    have := j.isLt
    omega

private noncomputable def compositionHeadEquiv (m ν : ℕ) :
    (Σ j : Fin (m - 1), {c : Composition (m - (j.val + 1)) // c.length = ν + 1}) ≃
      {c : Composition m // c.length = ν + 2} := by
  let e (x : Σ j : Fin (m - 1), {c : Composition (m - (j.val + 1)) // c.length = ν + 1}) :
      {c : Composition m // c.length = ν + 2} :=
    ⟨prependComposition x.1 x.2.val, by
      change x.2.val.length + 1 = ν + 2
      rw [x.2.property]⟩
  apply Equiv.ofBijective e
  constructor
  · rintro ⟨j,c⟩ ⟨k,d⟩ h
    have hb := congrArg (fun c : {c : Composition m // c.length = ν + 2} => c.val.blocks) h
    change (j.val + 1) :: c.val.blocks = (k.val + 1) :: d.val.blocks at hb
    have hjk : j = k := Fin.ext (Nat.succ.inj (List.cons.inj hb).1)
    subst k
    have hcd : c = d := Subtype.ext (Composition.ext (List.cons.inj hb).2)
    subst d
    rfl
  · rintro ⟨⟨blocks,hpos,hsum⟩,hlen⟩
    cases blocks with
    | nil => simp at hlen
    | cons j tail =>
      change (j :: tail).length = ν + 2 at hlen
      have htailLength : tail.length = ν + 1 := by
        simp only [List.length_cons] at hlen
        omega
      have htailPositive : 0 < tail.sum := by
        cases tail with
        | nil => simp at htailLength
        | cons i rest =>
          have hi : 0 < i := hpos (by simp)
          simp only [List.sum_cons]
          omega
      have hj : 0 < j := hpos (by simp)
      have htotal : j + tail.sum = m := hsum
      let k : Fin (m - 1) := ⟨j - 1, by omega⟩
      have hk : k.val + 1 = j := by
        change j - 1 + 1 = j
        omega
      let c : Composition (m - (k.val + 1)) :=
        ⟨tail, fun hi => hpos (List.mem_cons_of_mem _ hi), by omega⟩
      refine ⟨⟨k,⟨c,htailLength⟩⟩, Subtype.ext (Composition.ext ?_)⟩
      change (k.val + 1) :: tail = j :: tail
      rw [hk]

/-- The recursive scalar composition sum counts exactly the compositions of
the prescribed total order and length, weighted by their block coefficients. -/
theorem sum_composition_length_eq_orderedCompositionSum (a : ℕ → ℝ) : ∀ ν m : ℕ,
    (∑ c ∈ Finset.univ.filter (fun c : Composition m => c.length = ν),
      ∏ i, a (c.blocksFun i)) = orderedCompositionSum a ν m
  | 0, m => by
    by_cases hm : m = 0
    · subst m
      have hSet : Finset.univ.filter (fun c : Composition 0 => c.length = 0) =
          {Composition.ones 0} := by
        ext c
        have h : c = Composition.ones 0 := Composition.ext (by simp)
        subst c
        simp
      rw [hSet, Finset.sum_singleton, prod_composition_blocksFun]
      simp [orderedCompositionSum]
    · simp [orderedCompositionSum, hm]
  | 1, m => by
    by_cases hm : m = 0
    · subst m
      have hSet : Finset.univ.filter (fun c : Composition 0 => c.length = 1) = ∅ := by
        ext c
        have hc : c.length = 0 := c.length_eq_zero.mpr rfl
        simp [hc]
      simp [hSet, orderedCompositionSum]
    · have hm' : 0 < m := Nat.pos_of_ne_zero hm
      have hSet : Finset.univ.filter (fun c : Composition m => c.length = 1) =
          {Composition.single m hm'} := by
        ext c
        simp [Composition.eq_single_iff_length hm']
      rw [hSet, Finset.sum_singleton, prod_composition_blocksFun]
      simp [orderedCompositionSum, hm]
  | ν + 2, m => by
    let e := compositionHeadEquiv m ν
    rw [orderedCompositionSum]
    calc
      _ = ∑ c : {c : Composition m // c.length = ν + 2}, ∏ i, a (c.val.blocksFun i) :=
        Finset.sum_subtype _ (by simp) _
      _ = ∑ x : Σ j : Fin (m - 1), {c : Composition (m - (j.val + 1)) // c.length = ν + 1},
          a (x.1.val + 1) * ∏ i, a (x.2.val.blocksFun i) := by
        symm
        refine Fintype.sum_equiv e _ _ ?_
        rintro ⟨j,c⟩
        change a (j.val + 1) * (∏ i, a (c.val.blocksFun i)) =
          ∏ i, a ((prependComposition j c.val).blocksFun i)
        rw [prod_composition_blocksFun, prod_composition_blocksFun]
        rfl
      _ = ∑ j : Fin (m - 1), a (j.val + 1) * orderedCompositionSum a (ν + 1) (m - (j.val + 1)) := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro j _
        change (∑ c : {c : Composition (m - (j.val + 1)) // c.length = ν + 1},
          a (j.val + 1) * ∏ i, a (c.val.blocksFun i)) = _
        rw [← Finset.mul_sum]
        congr 1
        exact (Finset.sum_subtype _ (by simp) _).symm.trans
          (sum_composition_length_eq_orderedCompositionSum a (ν + 1) (m - (j.val + 1)))
      _ = _ := Fin.sum_univ_eq_sum_range
        (fun j => a (j + 1) * orderedCompositionSum a (ν + 1) (m - (j + 1))) (m - 1)

/-- Grouping the terms with at least two blocks by their length gives the
nonlinear sum used in the scalar factorial recurrence. -/
theorem sum_composition_two_le_eq_orderedCompositionSum (a b : ℕ → ℝ) (m : ℕ) :
    (∑ c ∈ Finset.univ.filter (fun c : Composition m => 2 ≤ c.length),
      b c.length * ∏ i, a (c.blocksFun i)) =
    ∑ ν ∈ Finset.range (m - 1), b (ν + 2) * orderedCompositionSum a (ν + 2) m := by
  let s := Finset.univ.filter (fun c : Composition m => 2 ≤ c.length)
  let g (c : Composition m) := c.length - 2
  have hg (c : Composition m) (hc : c ∈ s) : g c ∈ Finset.range (m - 1) := by
    have hlen := (Finset.mem_filter.mp hc).2
    have hle := c.length_le
    exact Finset.mem_range.mpr (by dsimp [g]; omega)
  calc
    _ = ∑ ν ∈ Finset.range (m - 1), ∑ c ∈ s.filter (fun c => g c = ν),
        b c.length * ∏ i, a (c.blocksFun i) := (Finset.sum_fiberwise_of_maps_to hg _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ν _
      have hFiber : s.filter (fun c => g c = ν) =
          Finset.univ.filter (fun c : Composition m => c.length = ν + 2) := by
        ext c
        simp only [s, g, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hFiber, ← sum_composition_length_eq_orderedCompositionSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      exact congrArg (fun k : ℕ => b k * ∏ i, a (c.blocksFun i)) (Finset.mem_filter.mp hc).2

end Schauder.Analyticity
