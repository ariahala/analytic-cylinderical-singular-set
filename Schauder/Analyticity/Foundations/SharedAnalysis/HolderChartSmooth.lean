import TauCeti.Analysis.Holder.OpenSet
import TauCeti.Analysis.Holder.MeanValue

/-! # Smooth chart functions in the finite-order Hölder spaces -/

namespace Schauder.Analyticity

open Metric Set TauCeti TopologicalSpace
open scoped NNReal ContDiff

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {α : ℝ≥0}

/-- A function that is `C^{m+1}` on an open neighborhood of a compact
convex set defines a `C^{m,α}` element on each open subset of the set. -/
def contDiffChartHolder (Ω : Opens E) {K U : Set E} (hΩK : (Ω : Set E) ⊆ K)
    (hKU : K ⊆ U) (hK : IsCompact K) (hKconv : Convex ℝ K) (hU : IsOpen U) (hα : α ≤ 1)
    (f : E → F) (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) : CkHolderSpaceOn m α Ω F := by
  have hC (x : E) (hx : x ∈ K) : ContDiffAt ℝ (m + 1 : ℕ) f x :=
    hf.contDiffAt (hU.mem_nhds (hKU hx))
  refine CkHolderSpaceOn.ofContDiffOn f
    ((hf.of_le (by exact_mod_cast m.le_succ)).mono (hΩK.trans hKU)) ?_ ?_
  · intro j hj
    have hD : ContinuousOn (iteratedFDeriv ℝ j f) K := fun x hx =>
      ((hC x hx).continuousAt_iteratedFDeriv (k := j)
        (by exact_mod_cast hj.trans m.le_succ)).continuousWithinAt
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hD
    exact ⟨B, fun x => hB x (hΩK x.property)⟩
  · have hD : ContDiffOn ℝ 1 (iteratedFDeriv ℝ m f) K := by
      intro x hx
      have hm : (1 : WithTop ℕ∞) + (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
        rw [add_comm]
        norm_cast
      exact ((hC x hx).iteratedFDeriv_right hm).contDiffWithinAt
    obtain ⟨C, hC⟩ := hD.exists_holderOnWith hKconv hK hα
    exact (HolderOnWith.holderWith (hC.mono hΩK)).memHolder

/-- Evaluation of the encoded chart function recovers the original point value. -/
theorem contDiffChartHolder_apply (Ω : Opens E) {K U : Set E} (hΩK : (Ω : Set E) ⊆ K)
    (hKU : K ⊆ U) (hK : IsCompact K) (hKconv : Convex ℝ K) (hU : IsOpen U) (hα : α ≤ 1)
    (f : E → F) (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) (x : Ω) :
    contDiffChartHolder Ω hΩK hKU hK hKconv hU hα f hf x = f x := by
  change CkHolderSpaceOn.ofContDiffOn _ _ _ _ _ = _
  exact CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _ _

end

end Schauder.Analyticity
