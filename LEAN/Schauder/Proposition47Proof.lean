import Schauder.Estimates.Exceptional.ExceptionalAssembly
import Schauder.Geometry.Link.Spectral.LinkExceptionalDecomposition

/-! Proposition 4.7 of the cylindrical Schauder estimates. -/

namespace Schauder

/-- The exceptional-mode estimate and its spine traces in the manuscript. -/
theorem proposition_4_7_proved : proposition_4_7 := by
  apply proposition_4_7_of_exceptional_range_eq_span
  intro l d Γ A k hk hmin
  exact exceptionalLinkRange_eq_span_subthreshold_orthogonal_translations A k hk hmin

end Schauder
