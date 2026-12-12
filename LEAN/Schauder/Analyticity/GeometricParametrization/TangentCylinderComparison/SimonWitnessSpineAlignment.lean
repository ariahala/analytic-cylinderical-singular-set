import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessRotation

/-! # Euclidean alignment with the tangent spine -/

namespace Schauder.Analyticity

open scoped InnerProductSpace

noncomputable section

variable {d n : ℕ}

open private gramInvSqrt from Schauder.Analyticity.Foundations.ModelCone.Cylinders

private theorem tiltMatrix_conjTranspose_apply (L : Vec n →L[ℝ] Vec d) (v : Vec d) :
    (Matrix.toEuclideanLin.symm L.toLinearMap).conjTranspose.toEuclideanLin v = L.adjoint v := by
  simp only [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearEquiv.apply_symm_apply,
    ContinuousLinearMap.adjoint_toLinearMap, ContinuousLinearMap.coe_coe]

/-- A displacement perpendicular to the tilted spine is horizontal after alignment. -/
theorem inverseSpineRotation_snd_eq_zero_of_adjoint_add_eq_zero
    (L : Vec n →L[ℝ] Vec d) (p : Vec d × Vec n) (h : L.adjoint p.1 + p.2 = 0) :
    (inverseSpineRotation L p).2 = 0 := by
  let M := Matrix.toEuclideanLin.symm L.toLinearMap
  change (gramInvSqrt M.conjTranspose).toEuclideanLin
    (M.conjTranspose.toEuclideanLin p.1 + p.2) = 0
  rw [show M.conjTranspose.toEuclideanLin p.1 = L.adjoint p.1 from
    tiltMatrix_conjTranspose_apply L p.1, h, map_zero]

private theorem gramInvSqrt_isHermitian (M : Matrix (Fin d) (Fin n) ℝ) :
    (gramInvSqrt M).IsHermitian := by
  let h := Matrix.isHermitian_one.add (Matrix.isHermitian_mul_conjTranspose_self M)
  have hc : IsSelfAdjoint (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (1 + M * M.conjTranspose)) :=
    IsSelfAdjoint.cfc
  rw [h.cfc_eq] at hc
  exact hc

private theorem inner_gramInvSqrt (M : Matrix (Fin d) (Fin n) ℝ) (x y : Vec d) :
    ⟪(gramInvSqrt M).toEuclideanLin x, y⟫_ℝ = ⟪x, (gramInvSqrt M).toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    (gramInvSqrt_isHermitian M).eq]

private theorem inner_spineRotation (L : Vec n →L[ℝ] Vec d) (p q : Vec d × Vec n) :
    ⟪(spineRotation L p).1, q.1⟫_ℝ + ⟪(spineRotation L p).2, q.2⟫_ℝ =
      ⟪p.1, (inverseSpineRotation L q).1⟫_ℝ + ⟪p.2, (inverseSpineRotation L q).2⟫_ℝ := by
  let M := Matrix.toEuclideanLin.symm L.toLinearMap
  let u := (gramInvSqrt M).toEuclideanLin p.1
  let v := (gramInvSqrt M.conjTranspose).toEuclideanLin p.2
  change ⟪u + L v, q.1⟫_ℝ + ⟪v - M.conjTranspose.toEuclideanLin u, q.2⟫_ℝ =
    ⟪p.1, (gramInvSqrt M).toEuclideanLin (q.1 - L q.2)⟫_ℝ +
      ⟪p.2, (gramInvSqrt M.conjTranspose).toEuclideanLin
        (M.conjTranspose.toEuclideanLin q.1 + q.2)⟫_ℝ
  have hTranspose (x : Vec d) : M.conjTranspose.toEuclideanLin x = L.adjoint x :=
    tiltMatrix_conjTranspose_apply L x
  rw [← inner_gramInvSqrt M, ← inner_gramInvSqrt M.conjTranspose]
  change ⟪u + L v, q.1⟫_ℝ + ⟪v - M.conjTranspose.toEuclideanLin u, q.2⟫_ℝ =
    ⟪u, q.1 - L q.2⟫_ℝ + ⟪v, M.conjTranspose.toEuclideanLin q.1 + q.2⟫_ℝ
  simp only [hTranspose, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  abel

/-- Alignment preserves squared Euclidean length in the split coordinates. -/
theorem norm_sq_inverseSpineRotation_add (L : Vec n →L[ℝ] Vec d) (p : Vec d × Vec n) :
    ‖(inverseSpineRotation L p).1‖ ^ 2 + ‖(inverseSpineRotation L p).2‖ ^ 2 =
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  have h := inner_spineRotation L (inverseSpineRotation L p) p
  rw [spineRotation_inverseSpineRotation] at h
  simpa only [real_inner_self_eq_norm_sq] using h.symm

end

end Schauder.Analyticity
