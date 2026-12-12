import Schauder.Estimates.Translation.Forcing.ForcingTraceRegularization

namespace Schauder

/-- Extend the radius-indexed forcing slices by zero outside the open radial interval. -/
noncomputable def degreeOneForcingSlice {n d : ℕ}
    (F : Set.Ioo (0 : ℝ) 1 → Vec n → Vec d) (r : ℝ) (y : Vec n) : Vec d :=
  if h : r ∈ Set.Ioo (0 : ℝ) 1 then F ⟨r, h⟩ y else 0

/-- Mollify the forcing slice at the scale of its own radial coordinate. -/
noncomputable def degreeOneSmoothedSlice {n d : ℕ}
    (F : Set.Ioo (0 : ℝ) 1 → Vec n → Vec d) (r : ℝ) (y : Vec n) : Vec d :=
  traceMollify (standardTraceBump n) (degreeOneForcingSlice F r) (r, y)

end Schauder
