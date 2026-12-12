import Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkMomentLabelInverse
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Finite selection of separating polynomial measurements -/

namespace Schauder.Analyticity

open Metric Set

/-- If scalar polynomial moment differentials detect every nonzero variation
of a finite-dimensional label, a single finite list detects them all. The
list can also be empty when the label space vanishes. -/
theorem exists_finite_injective_polynomialMomentDerivative
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}
    (L : MvPolynomial (Fin d) ℝ → V →L[ℝ] ℝ)
    (hsep : ∀ v : V, v ≠ 0 → ∃ P, L P v ≠ 0) :
    ∃ (m : ℕ) (P : Fin m → MvPolynomial (Fin d) ℝ),
      Function.Injective (fun v : V => fun i => L (P i) v) := by
  classical
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  let U (p : MvPolynomial (Fin d) ℝ) := {v : V | L p v ≠ 0}
  have hU (p) : IsOpen (U p) := isOpen_ne_fun (L p).continuous continuous_const
  have hcover : sphere (0 : V) 1 ⊆ ⋃ p, U p := by
    intro x hx
    have hx₁ : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
    have hx₀ : x ≠ 0 := fun h => by simpa [h] using hx₁
    obtain ⟨p, hp⟩ := hsep x hx₀
    exact mem_iUnion.mpr ⟨p, hp⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : V) 1).elim_finite_subcover U hU hcover
  let e := Fintype.equivFin s
  refine ⟨_, fun i => (e.symm i).val, fun x y hxy => ?_⟩
  by_contra hne
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hunit : NormedSpace.normalize (x - y) ∈ sphere (0 : V) 1 := by
    simpa only [mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hz
  obtain ⟨p, h⟩ := mem_iUnion.mp (hs hunit)
  obtain ⟨hp, hval⟩ := mem_iUnion.mp h
  have hpair := congrFun hxy (e ⟨p, hp⟩)
  have hequal : L p x = L p y := by simpa [e] using hpair
  apply hval
  change L p (‖x-y‖⁻¹ • (x-y)) = 0
  simp [map_sub, hequal]

end Schauder.Analyticity
