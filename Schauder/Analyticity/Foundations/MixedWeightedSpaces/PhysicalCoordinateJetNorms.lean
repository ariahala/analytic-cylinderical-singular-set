import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.AnnularSobolevCoordinateArray
import Schauder.Analysis.Holder.CylinderHolderContraction
import Schauder.LinkWeightedDerivatives
import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian

/-! # Coordinate realizations of physical base derivatives

The mixed norm uses nested Euclidean arrays of radial and axial derivatives.
Coordinate evaluation takes a base multilinear operator to these arrays.
-/

namespace Schauder.Analyticity

open scoped BigOperators ENNReal NNReal

open private norm_coordDir from Schauder.Analyticity.GeometricParametrization.InitialMixedControl.AnnularSobolevCoordinateArray

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation of a tensor of order zero. -/
noncomputable def physicalCoordinateJetZero (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : (Point n [×0]→L[ℝ] E) →L[ℝ] E :=
  ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Point n) E Fin.elim0

/-- Evaluation on the radial and axial coordinate directions. -/
noncomputable def physicalCoordinateJetOne (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : (Point n [×1]→L[ℝ] E) →L[ℝ] PiLp 2 (fun _ : Fin (n + 1) => E) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Point n) E (fun _ => coordDir n i))

/-- Evaluation on pairs of coordinate directions, with the two nested Euclidean
norms of the cylinder Hessian. -/
noncomputable def physicalCoordinateJetTwo (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : (Point n [×2]→L[ℝ] E) →L[ℝ]
      PiLp 2 (fun _ : Fin (n + 1) => PiLp 2 (fun _ : Fin (n + 1) => E)) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j =>
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Point n) E
            ![coordDir n i, coordDir n j]))

@[simp] theorem physicalCoordinateJetZero_apply (T : Point n [×0]→L[ℝ] E) :
    physicalCoordinateJetZero n E T = T Fin.elim0 := rfl

@[simp] theorem physicalCoordinateJetOne_apply (T : Point n [×1]→L[ℝ] E) (i : Fin (n + 1)) :
    physicalCoordinateJetOne n E T i = T (fun _ => coordDir n i) := rfl

@[simp] theorem physicalCoordinateJetTwo_apply (T : Point n [×2]→L[ℝ] E) (i j : Fin (n + 1)) :
    physicalCoordinateJetTwo n E T i j = T ![coordDir n i, coordDir n j] := rfl

theorem norm_physicalCoordinateJetZero_le (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ‖physicalCoordinateJetZero n E‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  simp

theorem norm_physicalCoordinateJetOne_le (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ‖physicalCoordinateJetOne n E‖ ≤ (n + 1 : ℕ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _)
  intro T
  calc
    _ ≤ ∑ i, ‖physicalCoordinateJetOne n E T i‖ := norm_piLp_two_le_sum _
    _ ≤ ∑ _i : Fin (n + 1), ‖T‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa [norm_coordDir] using T.le_opNorm (fun _ : Fin 1 => coordDir n i)
    _ = _ := by simp

theorem norm_physicalCoordinateJetTwo_le (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ‖physicalCoordinateJetTwo n E‖ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro T
  calc
    _ ≤ ∑ i, ‖physicalCoordinateJetTwo n E T i‖ := norm_piLp_two_le_sum _
    _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), ‖T‖ := by
      refine Finset.sum_le_sum fun i _ => (norm_piLp_two_le_sum _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      simpa [Fin.prod_univ_two, norm_coordDir] using T.le_opNorm ![coordDir n i, coordDir n j]
    _ = _ := by simp [pow_two, mul_assoc]

@[simp] theorem physicalCoordinateJetZero_iteratedFDeriv (u : Point n → E) (p : Point n) :
    physicalCoordinateJetZero n E (iteratedFDeriv ℝ 0 u p) = u p := rfl

theorem physicalCoordinateJetOne_iteratedFDeriv (u : Point n → E) (p : Point n) :
    physicalCoordinateJetOne n E (iteratedFDeriv ℝ 1 u p) = cylGradient u p := by
  ext i
  exact iteratedFDeriv_one_apply (𝕜 := ℝ) (f := u) (x := p) (fun _ => coordDir n i)

theorem physicalCoordinateJetOne_radial_smul (u : Point n → E) (p : Point n) :
    physicalCoordinateJetOne n E (p.1 • iteratedFDeriv ℝ 1 u p) = rCylGradient u p := by
  rw [map_smul, physicalCoordinateJetOne_iteratedFDeriv, rCylGradient]

theorem physicalCoordinateJetTwo_radial_smul {u : Point n → E} {p : Point n}
    (hu : ContDiffAt ℝ 2 u p) :
    physicalCoordinateJetTwo n E (p.1 • iteratedFDeriv ℝ 2 u p) = weightedHessian u p := by
  rw [map_smul]
  ext i j
  change p.1 • iteratedFDeriv ℝ 2 u p ![coordDir n i, coordDir n j] = _
  rw [iteratedFDeriv_two_apply]
  exact congrArg (p.1 • ·) (dirDeriv_dirDeriv_eq_secondFDeriv hu _ _).symm

theorem physicalCoordinateJetTwo_radial_sq_smul {u : Point n → E} {p : Point n}
    (hu : ContDiffAt ℝ 2 u p) :
    physicalCoordinateJetTwo n E (p.1 ^ 2 • iteratedFDeriv ℝ 2 u p) = rSqCylHessian u p := by
  rw [pow_two, ← smul_smul, map_smul, physicalCoordinateJetTwo_radial_smul hu, rSqCylHessian]

end Schauder.Analyticity
