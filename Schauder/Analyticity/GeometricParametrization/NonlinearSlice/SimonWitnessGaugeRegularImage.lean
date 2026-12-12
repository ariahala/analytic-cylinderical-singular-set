import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionOverlap
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalGeometry

/-! # Regular image of a physical slice root on the inner annulus -/

namespace Schauder.Analyticity

open Metric Set

variable {d n : ℕ} {Γ : Set (Vec d)} {B : Type*}

/-- A physical slice root with a radial margin represents a point of the
regular horizontal witness. -/
theorem UnitAnnulusPhysicalIsRoot.mem_regular_of_horizontal
    {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
    {h : UnitAnnulusPhysicalBase Γ n → Vec d} {a : Vec d} {b : B}
    {x : UnitAnnulusPhysicalBase Γ n} {z : UnitAnnulusPhysicalRoot Γ}
    {o : Vec d × Vec n} {ρ η : ℝ} {Reg : Set (Vec d × Vec n)}
    (hRoot : UnitAnnulusPhysicalIsRoot Θ T h a b x z)
    (hz : z ∈ ball (unitAnnulusPhysicalModel x) η) (hη : η ≤ 1 / 8)
    (hr : x.1 ∈ Icc (7 / 8) (11 / 8)) (hy : ‖x.2.2‖ ≤ 1)
    (hRegular : ∀ p : UnitAnnulusPhysicalBase Γ n,
      p.1 ∈ Icc (3 / 4) (3 / 2) → ‖p.2.2‖ ≤ 1 →
        o + ρ • unitAnnulusHorizontalGraph h p ∈ Reg) :
    o + ρ • (a + x.1 • Θ (b, x.2.1) + T (b, x.2.1) z.2.2, x.2.2) ∈ Reg := by
  have hDist : dist z.1 x.1 < η := by
    have hprod := mem_ball.mp hz
    rw [Prod.dist_eq, max_lt_iff] at hprod
    exact hprod.1
  rw [Real.dist_eq, abs_lt] at hDist
  have hRadial : z.1 ∈ Icc (3 / 4) (3 / 2) :=
    ⟨by linarith only [hDist.1, hr.1, hη], by linarith only [hDist.2, hr.2, hη]⟩
  have hPoint := hRegular (z.1, z.2.1, x.2.2) hRadial hy
  have hEq : z.1 • z.2.1.val + h (z.1, z.2.1, x.2.2) =
      a + x.1 • Θ (b, x.2.1) + T (b, x.2.1) z.2.2 := sub_eq_zero.mp hRoot.2
  simpa only [unitAnnulusHorizontalGraph, hEq] using hPoint

end Schauder.Analyticity
