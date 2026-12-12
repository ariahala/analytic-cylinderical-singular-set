import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The finite-order Faà di Bruno remainder for smooth maps -/

namespace Schauder.Analyticity

open scoped BigOperators ContDiff

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Bound the remainder after subtracting the outer differential applied to
the highest inner derivative. This only uses differentiability through the
order being estimated. The first-derivative term is removed before applying
Faà di Bruno. -/
theorem norm_iteratedFDeriv_comp_sub_linear_le_orderedPartitions
    {f : E → F} {g : F → G} {x : E} {m : ℕ} (hm : 0 < m)
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g (f x))
    (a b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hInner : ∀ i ≤ m, 0 < i → ‖iteratedFDeriv ℝ i f x‖ ≤ (i.factorial : ℝ) * a i)
    (hOuter : ∀ i ≤ m, 2 ≤ i → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ (i.factorial : ℝ) * b i) :
    ‖iteratedFDeriv ℝ m (g ∘ f) x -
        (fderiv ℝ g (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ m f x)‖ ≤
      ∑ c : OrderedFinpartition m, (c.length.factorial : ℝ) *
        (if 2 ≤ c.length then b c.length else 0) *
        ∏ i, ((c.partSize i).factorial : ℝ) * a (c.partSize i) := by
  let L : F →L[ℝ] G := fderiv ℝ g (f x)
  let g₀ := g - (L : F → G)
  have hg₀ : ContDiffAt ℝ m g₀ (f x) := hg.sub L.contDiff.contDiffAt
  have hrem : iteratedFDeriv ℝ m (g₀ ∘ f) x = iteratedFDeriv ℝ m (g ∘ f) x -
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ m f x) := by
    change iteratedFDeriv ℝ m (g ∘ f - L ∘ f) x = _
    rw [iteratedFDeriv_sub_apply (hg.comp x hf) (L.contDiff.contDiffAt.comp x hf),
      L.iteratedFDeriv_comp_left hf le_rfl]
  have hzero : fderiv ℝ g₀ (f x) = 0 := by
    have hdiff : DifferentiableAt ℝ g (f x) := hg.differentiableAt (by exact_mod_cast hm.ne')
    change fderiv ℝ (g - (L : F → G)) (f x) = 0
    rw [fderiv_sub hdiff L.differentiableAt, L.fderiv]
    exact sub_self _
  have hLinHigh (i : ℕ) (hi : 2 ≤ i) : iteratedFDeriv ℝ i (L : F → G) (f x) = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have hL : fderiv ℝ (L : F → G) = fun _ => L := funext fun _ => L.fderiv
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hL,
      iteratedFDeriv_const_of_ne (show j ≠ 0 by omega)]
    change (continuousMultilinearCurryRightEquiv' ℝ j F G).symm 0 = 0
    ext w
    simp
  have hOut (i : ℕ) (hi : i ≤ m) (hi₀ : 0 < i) :
      ‖iteratedFDeriv ℝ i g₀ (f x)‖ ≤ (i.factorial : ℝ) * (if 2 ≤ i then b i else 0) := by
    by_cases h : 2 ≤ i
    · have hgin : ContDiffAt ℝ i g (f x) := hg.of_le (by exact_mod_cast hi)
      change ‖iteratedFDeriv ℝ i (g - (L : F → G)) (f x)‖ ≤ _
      rw [iteratedFDeriv_sub_apply hgin L.contDiff.contDiffAt, hLinHigh i h, sub_zero, ite_eq_left h]
      exact hOuter i hi h
    · have hi₁ : i = 1 := by omega
      subst i
      simp [norm_iteratedFDeriv_one, hzero]
  rw [← hrem, iteratedFDeriv_comp hg₀ hf le_rfl]
  change ‖∑ c : OrderedFinpartition m, c.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ c.length g₀ (f x)) (fun i => iteratedFDeriv ℝ (c.partSize i) f x)‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
  apply mul_le_mul (hOut c.length c.length_le (c.length_pos hm))
  · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hInner (c.partSize i) (c.partSize_le i) (c.partSize_pos i))
  · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (by split <;> simp [hb])

end Schauder.Analyticity
