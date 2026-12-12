import Schauder.Geometry.Link.Jets.LinkProjectedSectionFirstDerivBound

namespace Schauder

open Filter
open scoped Topology

/-- The derivative discarded by a varying projection is controlled by the value of a section fixed by that projection. -/
theorem norm_fderiv_le_projected_add_of_eventually_fixed {l d : ℕ}
    {P : Vec l → (Vec d →L[ℝ] Vec d)} {u : Vec l → Vec d} {p : Vec l}
    (hP : DifferentiableAt ℝ P p) (hu : DifferentiableAt ℝ u p)
    (hfixed : (fun x => P x (u x)) =ᶠ[𝓝 p] u) (v : Vec l) :
    ‖fderiv ℝ u p v‖ ≤ ‖P p (fderiv ℝ u p v)‖ +
      ‖fderiv ℝ P p‖ * ‖u p‖ * ‖v‖ := by
  rw [mul_right_comm ‖fderiv ℝ P p‖ ‖u p‖ ‖v‖]
  exact norm_fderiv_projectedSection_le hP hu hfixed.symm v

end Schauder
