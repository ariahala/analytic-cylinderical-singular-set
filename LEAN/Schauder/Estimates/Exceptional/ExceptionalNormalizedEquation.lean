import Schauder.SuperlinearEstimate
import Schauder.Analysis.Calculus.CoordinateProductHessian
import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian

/-! The normalized base operator for the exceptional equation. -/

namespace Schauder

open scoped ContDiff

/-- Multiplying the normalized unknown by the radius recovers the original
translation operator and produces the shift in the exceptional equation. -/
theorem radial_smul_translationOp_sub_eq_normalizedSuperlinearBase
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {q : Point n → E} {p : Point n} (hr : p.1 ≠ 0)
    (hq : ContDiffAt ℝ 2 q p) :
    p.1 • translationOp k (fun x => x.1 • q x) p - ((k : ℝ) - 1) • q p =
      normalizedSuperlinearBase k q p := by
  let ℓ := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  let z : Point n → E := fun x => ℓ x • q x
  have hz : ContDiffAt ℝ 2 z p := ℓ.contDiff.contDiffAt.smul hq
  have hz₁ : dirDeriv (radialDir n) z p = p.1 • dirDeriv (radialDir n) q p + q p := by
    have h := ℓ.hasFDerivAt.smul (hq.differentiableAt (by norm_num)).hasFDerivAt
    change HasFDerivAt z (ℓ p • fderiv ℝ q p + ℓ.smulRight (q p)) p at h
    rw [dirDeriv, h.fderiv]
    simp [dirDeriv, ℓ, radialDir]
  have h₂ (a : Point n) :
      dirDeriv a (dirDeriv a z) p =
        p.1 • dirDeriv a (dirDeriv a q) p + ℓ a • dirDeriv a q p + ℓ a • dirDeriv a q p := by
    rw [dirDeriv_dirDeriv_eq_secondFDeriv hz, dirDeriv_dirDeriv_eq_secondFDeriv hq]
    have h := coordinateProduct_weighted_hessian ℓ q p a a hq
    change p.1 • fderiv ℝ (fderiv ℝ q) p a a =
      fderiv ℝ (fderiv ℝ z) p a a - ℓ a • dirDeriv a q p - ℓ a • dirDeriv a q p at h
    rw [h]
    abel
  have hz₂ : dirDeriv (radialDir n) (dirDeriv (radialDir n) z) p =
      p.1 • dirDeriv (radialDir n) (dirDeriv (radialDir n) q) p +
        dirDeriv (radialDir n) q p + dirDeriv (radialDir n) q p := by
    simpa [ℓ, radialDir] using h₂ (radialDir n)
  have hzt (i : Fin n) :
      dirDeriv (tangentDir i) (dirDeriv (tangentDir i) z) p =
        p.1 • dirDeriv (tangentDir i) (dirDeriv (tangentDir i) q) p := by
    simpa [ℓ, tangentDir] using h₂ (tangentDir i)
  change p.1 • translationOp k z p - ((k : ℝ) - 1) • q p = _
  rw [translationOp, hz₁, hz₂, normalizedSuperlinearBase]
  simp_rw [hzt, ← Finset.smul_sum, smul_add, smul_smul]
  have hcancel : p.1 * (((k : ℝ) - 1) / p.1) = (k : ℝ) - 1 := by
    rw [mul_div_cancel₀ _ hr]
  have hcancel₂ : ((k : ℝ) - 1) / p.1 * p.1 = (k : ℝ) - 1 := by
    rw [div_mul_cancel₀ _ hr]
  rw [hcancel₂, hcancel]
  module

end Schauder
