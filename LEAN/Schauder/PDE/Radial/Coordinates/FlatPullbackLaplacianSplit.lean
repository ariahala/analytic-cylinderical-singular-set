import Schauder.Basic
import Schauder.Analysis.Calculus.SecondFDerivLinearPullback

open scoped BigOperators

namespace Schauder

/-- Pull back each second derivative along `L`, then split the sum into
the first `k` and last `n` directions. -/
theorem sum_secondFDeriv_flat_pullback_split {k n : ℕ}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Vec (k + n) →L[ℝ] E) (u : E → F) (x : Vec (k + n))
    (e : Fin (k + n) → Vec (k + n)) (hu : ContDiffAt ℝ 2 u (L x)) :
    (∑ i : Fin (k + n),
      fderiv ℝ (fderiv ℝ (fun q : Vec (k + n) => u (L q))) x (e i) (e i)) =
      (∑ i : Fin k, fderiv ℝ (fderiv ℝ u) (L x)
        (L (e (Fin.castAdd n i))) (L (e (Fin.castAdd n i)))) +
      (∑ j : Fin n, fderiv ℝ (fderiv ℝ u) (L x)
        (L (e (Fin.natAdd k j))) (L (e (Fin.natAdd k j)))) := by
  calc
    _ = ∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ u) (L x) (L (e i)) (L (e i)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact fderiv_fderiv_comp_clm_apply_of_contDiffAt L u x (e i) (e i) hu
    _ = _ := by rw [Fin.sum_univ_add]

end Schauder
