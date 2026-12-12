import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonDegreeOneSourceEquation
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonWeightedEulerFluxRemainder

/-! # Reconstruction of the degree-one Euler balance and its linearization -/

namespace Schauder.Analyticity

open Module
open scoped ContDiff InnerProductSpace

noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Basis reconstruction preserves the regularity of the scalar Euler tests. -/
theorem contDiffAt_simonJacobiCurrentVector {F : X → E → ℝ} {x : X} {m : ℕ∞ω}
    (hF : ∀ u, ContDiffAt ℝ m (fun y => F y u) x) :
    ContDiffAt ℝ m (fun y => simonJacobiCurrentVector (F y)) x := by
  let e := stdOrthonormalBasis ℝ E
  change ContDiffAt ℝ m (fun y => ∑ i, F y (e i) • e i) x
  exact ContDiffAt.sum fun i _ => (hF (e i)).smul_const (e i)

/-- The derivative of the finite-dimensional Euler vector is reconstructed
from the derivatives of the scalar tests in the same basis. -/
theorem fderiv_simonJacobiCurrentVector_apply {F : X → E → ℝ} {x : X}
    (hF : ∀ u, DifferentiableAt ℝ (fun y => F y u) x) (z : X) :
    fderiv ℝ (fun y => simonJacobiCurrentVector (F y)) x z =
      simonJacobiCurrentVector (fun u => fderiv ℝ (fun y => F y u) x z) := by
  let e := stdOrthonormalBasis ℝ E
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hF (e i)).hasFDerivAt.smul_const (e i)
  change fderiv ℝ (fun y => ∑ i, F y (e i) • e i) x z = ∑ i, fderiv ℝ (fun y => F y (e i)) x z • e i
  rw [h.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]

/-- The normalized degree-one model is recovered by the Riesz reconstruction
of its Euclidean test pairings. -/
theorem simonJacobiCurrentVector_inner (a : E) :
    simonJacobiCurrentVector (fun u => ⟪a,u⟫_ℝ) = a := by
  let e := stdOrthonormalBasis ℝ E
  simpa only [simonJacobiCurrentVector, OrthonormalBasis.repr_apply_apply, real_inner_comm a] using e.sum_repr a

end
end Schauder.Analyticity
