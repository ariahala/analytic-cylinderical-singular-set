import Mathlib.Topology.Semicontinuity.Basic
import Schauder.Basic

/-!
# Lower semicontinuity of the cylinder Hölder norm
-/

namespace Schauder.Analyticity

open Filter Set
open scoped ENNReal NNReal Topology

variable {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E] {n : ℕ}

/-- Continuity of each interior jet value gives lower semicontinuity of the
sum of the supremum and joint Hölder seminorm under the same limit. -/
theorem lowerSemicontinuousWithinAt_cylHolder_of_pointwise (α : ℝ≥0) (R : ℝ)
    {u : T → Point n → E} {s : Set T} {x : T}
    (hu : ∀ p ∈ cylinder n R, ContinuousWithinAt (fun z => u z p) s x) :
    LowerSemicontinuousWithinAt (fun z => cylHolder α R (u z)) s x := by
  have hsup : LowerSemicontinuousWithinAt (fun z => cylSup R (u z)) s x := by
    apply lowerSemicontinuousWithinAt_iSup
    intro p
    exact (ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (hu p p.property).norm).lowerSemicontinuousWithinAt
  have hseminorm : LowerSemicontinuousWithinAt (fun z =>
      ⨆ p : cylinder n R, ⨆ q : cylinder n R, ⨆ (_ : p ≠ q),
        ENNReal.ofReal (‖u z p - u z q‖ / jointDist p.val q.val ^ (α : ℝ))) s x := by
    apply lowerSemicontinuousWithinAt_iSup
    intro p
    apply lowerSemicontinuousWithinAt_biSup
    intro q _
    exact (ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (((hu p p.property).sub (hu q q.property)).norm.div_const _)).lowerSemicontinuousWithinAt
  exact hsup.add hseminorm

/-- The value at the limit of a lower semicontinuous norm inherits any
eventual upper bound on the approaching norms. -/
theorem le_of_lowerSemicontinuousWithinAt_of_eventually_le
    {u : T → ℝ≥0∞} {s : Set T} {x : T} {C : ℝ≥0∞} [NeBot (𝓝[s] x)]
    (hu : LowerSemicontinuousWithinAt u s x) (hC : ∀ᶠ y in 𝓝[s] x, u y ≤ C) : u x ≤ C := by
  by_contra! h
  exact ((hu C h).and hC).exists.elim fun _ hy => hy.1.not_ge hy.2

end Schauder.Analyticity
