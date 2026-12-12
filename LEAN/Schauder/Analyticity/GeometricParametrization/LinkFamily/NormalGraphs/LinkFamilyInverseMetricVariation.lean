import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Normed

namespace Schauder.Analyticity

open scoped Matrix.Norms.Operator

/-- The first variation of an inverse metric entry for a matrix curve whose
base matrix is nonsingular. The hypotheses and conclusion are entrywise. -/
theorem hasDerivAt_inverseMatrix_apply_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀)
    (hdet : (M t₀).det ≠ 0) (a b : ι) :
    HasDerivAt (fun t => (M t)⁻¹ a b) ((-((M t₀)⁻¹ * M' * (M t₀)⁻¹)) a b) t₀ := by
  let e : (ι → ι → ℝ) ≃L[ℝ] Matrix ι ι ℝ := Matrix.ofContinuousLinearEquiv ℝ
  have hEntries : HasDerivAt (fun t i j => M t i j) (fun i j => M' i j) t₀ :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hM i)
  have hMatrix : HasDerivAt M M' t₀ :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hEntries
  obtain ⟨u, hu⟩ := (M t₀).isUnit_iff_isUnit_det.mpr hdet.isUnit
  have hInverse := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t₀ hMatrix hu
  have hInverseMatrix :
      HasDerivAt (fun t => (M t)⁻¹) (-((M t₀)⁻¹ * M' * (M t₀)⁻¹)) t₀ := by
    simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, Matrix.coe_units_inv, hu] using! hInverse
  have hInverseEntries : HasDerivAt (fun t i j => (M t)⁻¹ i j)
      (fun i j => (-((M t₀)⁻¹ * M' * (M t₀)⁻¹)) i j) t₀ :=
    e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hInverseMatrix
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hInverseEntries a) b

end Schauder.Analyticity
