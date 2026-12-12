import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! # The higher-degree part of an analytic composition coefficient -/

namespace Schauder.Analyticity

open scoped BigOperators

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Separate the term linear in the order-`m` inner coefficient. Every
remaining ordered composition has at least two blocks and uses only
strictly lower positive orders of the inner coefficient. -/
theorem norm_comp_sub_single_le (q : FormalMultilinearSeries ℝ F G)
    (p : FormalMultilinearSeries ℝ E F) {m : ℕ} (hm : 0 < m) :
    ‖q.comp p m - q.compAlongComposition p (Composition.single m hm)‖ ≤
      ∑ c ∈ Finset.univ.erase (Composition.single m hm), ‖q c.length‖ *
        ∏ i, ‖p (c.blocksFun i)‖ := by
  classical
  let c₀ := Composition.single m hm
  let term (c : Composition m) := q.compAlongComposition p c
  change ‖(∑ c, term c) - term c₀‖ ≤ _
  rw [← Finset.sum_erase_add _ term (Finset.mem_univ c₀), add_sub_cancel_right]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => q.compAlongComposition_norm p c)

/-- The single-block term of the composition is the outer first
coefficient applied to the full inner coefficient. -/
theorem compAlongComposition_single_apply (q : FormalMultilinearSeries ℝ F G)
    (p : FormalMultilinearSeries ℝ E F) {m : ℕ} (hm : 0 < m) (w : Fin m → E) :
    q.compAlongComposition p (Composition.single m hm) w = q 1 (fun _ => p m w) := by
  rw [FormalMultilinearSeries.compAlongComposition_apply, FormalMultilinearSeries.applyComposition_single]
  exact q.congr (Composition.single_length hm) (fun _ _ _ => rfl)

/-- Bound the remainder after subtracting the linear term in the highest
derivative of a composition. Passing from power coefficients to iterated
derivatives costs exactly the factorial of the total order. -/
theorem norm_iteratedFDeriv_comp_sub_linear_le [CompleteSpace F] [CompleteSpace G]
    {f : E → F} {g : F → G} {x : E} {p : FormalMultilinearSeries ℝ E F}
    {q : FormalMultilinearSeries ℝ F G} (hf : HasFPowerSeriesAt f p x)
    (hg : HasFPowerSeriesAt g q (f x)) {m : ℕ} (hm : 0 < m) :
    ‖iteratedFDeriv ℝ m (g ∘ f) x -
        (fderiv ℝ g (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ m f x)‖ ≤
      (m.factorial : ℝ) * ∑ c ∈ Finset.univ.erase (Composition.single m hm),
        ‖q c.length‖ * ∏ i, ‖p (c.blocksFun i)‖ := by
  classical
  let c₀ := Composition.single m hm
  let B : ℝ := ∑ c ∈ Finset.univ.erase c₀, ‖q c.length‖ * ∏ i, ‖p (c.blocksFun i)‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  let L : F →L[ℝ] G := continuousMultilinearCurryFin1 ℝ F G (q 1)
  have hL : fderiv ℝ g (f x) = L := hg.hasFDerivAt.fderiv
  have hgf := hg.comp hf
  obtain ⟨_, hfb⟩ := hf
  obtain ⟨_, hgfb⟩ := hgf
  rw [hL]
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) hB)
  intro w
  change ‖iteratedFDeriv ℝ m (g ∘ f) x w - L (iteratedFDeriv ℝ m f x w)‖ ≤
    (m.factorial : ℝ) * B * ∏ i, ‖w i‖
  rw [hgfb.iteratedFDeriv_eq_sum_of_completeSpace, hfb.iteratedFDeriv_eq_sum_of_completeSpace,
    map_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin m), ‖(q.comp p) m (w ∘ σ) - L (p m (w ∘ σ))‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), B * ∏ i, ‖w i‖ := by
      apply Finset.sum_le_sum
      intro σ _
      have hlinear : L (p m (w ∘ σ)) = q.compAlongComposition p c₀ (w ∘ σ) :=
        (compAlongComposition_single_apply q p hm _).symm
      have hprod : ∏ i, ‖(w ∘ σ) i‖ = ∏ i, ‖w i‖ := Equiv.prod_comp σ (fun i => ‖w i‖)
      rw [hlinear]
      change ‖((q.comp p) m - q.compAlongComposition p c₀) (w ∘ σ)‖ ≤ _
      rw [← hprod]
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_comp_sub_single_le q p hm) (by positivity))
    _ = _ := by
      simp [B, Fintype.card_perm, mul_assoc]

end Schauder.Analyticity
