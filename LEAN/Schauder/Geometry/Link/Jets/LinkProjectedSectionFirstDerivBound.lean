import Schauder.Geometry.Link.Charts.LinkTangentFiber

namespace Schauder

open Filter
open scoped Topology

theorem norm_fderiv_projectedSection_le {l d : ℕ}
    {P : Vec l → Vec d →L[ℝ] Vec d} {u : Vec l → Vec d} {p : Vec l}
    (hP : DifferentiableAt ℝ P p) (hu : DifferentiableAt ℝ u p)
    (hfixed : u =ᶠ[𝓝 p] (fun x => P x (u x))) (v : Vec l) :
    ‖fderiv ℝ u p v‖ ≤ ‖P p (fderiv ℝ u p v)‖ +
      ‖fderiv ℝ P p‖ * ‖v‖ * ‖u p‖ := by
  have hcompose := hP.hasFDerivAt.clm_apply hu.hasFDerivAt
  have hidentity (w : Vec l) :
      fderiv ℝ u p w =
        fderiv ℝ P p w (u p) + P p (fderiv ℝ u p w) := by
    have h := (hcompose.congr_of_eventuallyEq hfixed).fderiv
    have hEval := congrArg (fun L : Vec l →L[ℝ] Vec d => L w) h
    simpa [add_comm] using hEval
  have herror : ‖fderiv ℝ P p v (u p)‖ ≤
      ‖fderiv ℝ P p‖ * ‖v‖ * ‖u p‖ := by
    calc
      ‖fderiv ℝ P p v (u p)‖ ≤ ‖fderiv ℝ P p v‖ * ‖u p‖ :=
        (fderiv ℝ P p v).le_opNorm (u p)
      _ ≤ (‖fderiv ℝ P p‖ * ‖v‖) * ‖u p‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ P p).le_opNorm v) (norm_nonneg (u p))
  calc
    ‖fderiv ℝ u p v‖ =
        ‖fderiv ℝ P p v (u p) + P p (fderiv ℝ u p v)‖ :=
          congrArg (fun z : Vec d => ‖z‖) (hidentity v)
    _ ≤ ‖fderiv ℝ P p v (u p)‖ + ‖P p (fderiv ℝ u p v)‖ := norm_add_le _ _
    _ ≤ ‖P p (fderiv ℝ u p v)‖ + ‖fderiv ℝ P p‖ * ‖v‖ * ‖u p‖ := by
      rw [add_comm ‖fderiv ℝ P p v (u p)‖ ‖P p (fderiv ℝ u p v)‖]
      exact add_le_add (le_refl _) herror

end Schauder
