import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessHorizontalCoverage

/-! # Axial tilt of a rotated horizontal displacement -/

namespace Schauder.Analyticity

variable {d n : ℕ}

open private gramInvSqrt from Schauder.Analyticity.Foundations.ModelCone.Cylinders
open private tiltMatrix_conjTranspose_apply from Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessSpineAlignment

/-- A displacement with zero aligned axial component acquires physical axial
size at most the tilt norm times its aligned transverse size. -/
theorem norm_spineRotation_snd_le_mul_of_snd_eq_zero
    (L : Vec n →L[ℝ] Vec d) (p : Vec d × Vec n) (hp : p.2 = 0) :
    ‖(spineRotation L p).2‖ ≤ ‖L‖ * ‖p.1‖ := by
  have hAxial : (spineRotation L p).2 = -L.adjoint (spineRotation L p).1 := by
    let M := Matrix.toEuclideanLin.symm L.toLinearMap
    let u := (gramInvSqrt M).toEuclideanLin p.1
    let v := (gramInvSqrt M.conjTranspose).toEuclideanLin p.2
    have hv : v = 0 := by simp only [v, hp, map_zero]
    change v - M.conjTranspose.toEuclideanLin u = -L.adjoint (u + L v)
    rw [hv, map_zero, add_zero, zero_sub, tiltMatrix_conjTranspose_apply L u]
  have hLength := norm_sq_spineRotation_add L p
  rw [hp, norm_zero] at hLength
  have hTransverse : ‖(spineRotation L p).1‖ ≤ ‖p.1‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith only [hLength, sq_nonneg ‖(spineRotation L p).2‖])
  calc
    ‖(spineRotation L p).2‖ = ‖L.adjoint (spineRotation L p).1‖ := by rw [hAxial, norm_neg]
    _ ≤ ‖L.adjoint‖ * ‖(spineRotation L p).1‖ := L.adjoint.le_opNorm _
    _ ≤ ‖L‖ * ‖p.1‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left hTransverse (norm_nonneg _)

end Schauder.Analyticity
