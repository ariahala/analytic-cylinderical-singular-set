import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonHorizontalStraighteningAnalytic

/-! # The spine rotation as a continuous linear coordinate change -/

namespace Schauder.Analyticity

open Filter
open scoped ContDiff Topology

noncomputable section

variable {d n : ℕ}

open private gramInvSqrt from Schauder.Analyticity.Foundations.ModelCone.Cylinders
open private gramInvSqrt_sandwich from Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonHorizontalStraightening

/-- Transposition in the orthonormal transverse and axial coordinates. -/
private def tiltTranspose : (Vec n →L[ℝ] Vec d) →L[ℝ] (Vec d →L[ℝ] Vec n) :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Matrix.toEuclideanLin.toLinearMap.comp
      ((Matrix.transposeLinearEquiv (Fin d) (Fin n) ℝ ℝ).toLinearMap.comp
        (Matrix.toEuclideanLin.symm.toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))))).toContinuousLinearMap

private theorem tiltTranspose_matrix (L : Vec n →L[ℝ] Vec d) :
    Matrix.toEuclideanLin.symm (tiltTranspose L).toLinearMap =
      (Matrix.toEuclideanLin.symm L.toLinearMap).conjTranspose := by
  change Matrix.toEuclideanLin.symm (Matrix.toEuclideanLin _) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private abbrev rotationBlock (L : Vec n →L[ℝ] Vec d) :=
  (horizontalStraighteningMap L).toContinuousLinearMap

private theorem contDiffAt_rotationBlock :
    ContDiffAt ℝ ∞ (rotationBlock (d := d) (n := n)) 0 := by
  let : CompleteSpace (Vec d →L[ℝ] Vec d) := FiniteDimensional.completeSpace ℝ _
  exact analyticAt_horizontalStraighteningMap.contDiffAt

private theorem contDiffAt_rotationBlock_transpose :
    ContDiffAt ℝ ∞ (fun L : Vec n →L[ℝ] Vec d => rotationBlock (tiltTranspose L)) 0 := by
  let : CompleteSpace (Vec n →L[ℝ] Vec n) := FiniteDimensional.completeSpace ℝ _
  exact (analyticAt_horizontalStraighteningMap.comp_of_eq (tiltTranspose.analyticAt 0)
    (map_zero _)).contDiffAt

/-- The canonical spine rotation on the product with its usual product norm. -/
def spineRotationCLM (L : Vec n →L[ℝ] Vec d) : (Vec d × Vec n) →L[ℝ] (Vec d × Vec n) :=
  let U := (rotationBlock L).comp (ContinuousLinearMap.fst ℝ (Vec d) (Vec n))
  let V := (rotationBlock (tiltTranspose L)).comp (ContinuousLinearMap.snd ℝ (Vec d) (Vec n))
  (U + L.comp V).prod (V - (tiltTranspose L).comp U)

@[simp] theorem spineRotationCLM_apply (L : Vec n →L[ℝ] Vec d) (p : Vec d × Vec n) :
    spineRotationCLM L p = spineRotation L p := by
  unfold spineRotationCLM rotationBlock horizontalStraighteningMap
  rw [tiltTranspose_matrix]
  rfl

@[simp] theorem spineRotationCLM_zero :
    spineRotationCLM (0 : Vec n →L[ℝ] Vec d) = 1 := by
  apply ContinuousLinearMap.ext
  intro p
  simp [spineRotationCLM, rotationBlock]

/-- The operator-valued rotation depends smoothly on the tilt near the zero tilt. -/
theorem contDiffAt_spineRotationCLM :
    ContDiffAt ℝ ∞ (spineRotationCLM (d := d) (n := n)) 0 := by
  let U (L : Vec n →L[ℝ] Vec d) :=
    (rotationBlock L).comp (ContinuousLinearMap.fst ℝ (Vec d) (Vec n))
  let V (L : Vec n →L[ℝ] Vec d) :=
    (rotationBlock (tiltTranspose L)).comp (ContinuousLinearMap.snd ℝ (Vec d) (Vec n))
  have ht := (tiltTranspose (n := n) (d := d)).contDiff.contDiffAt (x := 0) (n := ∞)
  have hU : ContDiffAt ℝ ∞ U 0 :=
    contDiffAt_rotationBlock.clm_comp contDiffAt_const
  have hV : ContDiffAt ℝ ∞ V 0 := contDiffAt_rotationBlock_transpose.clm_comp contDiffAt_const
  have h := (hU.add (contDiffAt_id.clm_comp hV)).prodMk (hV.sub (ht.clm_comp hU))
  exact (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp _ h

theorem tendsto_spineRotationCLM_zero :
    Tendsto (spineRotationCLM (d := d) (n := n)) (𝓝 0) (𝓝 1) := by
  simpa only [← spineRotationCLM_zero] using
    (contDiffAt_spineRotationCLM (d := d) (n := n)).continuousAt.tendsto

/-- The inverse coordinate rotation as an operator on the product. -/
def inverseSpineRotationCLM (L : Vec n →L[ℝ] Vec d) : (Vec d × Vec n) →L[ℝ] (Vec d × Vec n) :=
  let F := ContinuousLinearMap.fst ℝ (Vec d) (Vec n)
  let S := ContinuousLinearMap.snd ℝ (Vec d) (Vec n)
  ((rotationBlock L).comp (F - L.comp S)).prod
    ((rotationBlock (tiltTranspose L)).comp ((tiltTranspose L).comp F + S))

@[simp] theorem inverseSpineRotationCLM_apply (L : Vec n →L[ℝ] Vec d) (p : Vec d × Vec n) :
    inverseSpineRotationCLM L p = inverseSpineRotation L p := by
  unfold inverseSpineRotationCLM rotationBlock horizontalStraighteningMap
  rw [tiltTranspose_matrix]
  rfl

/-- The inverse rotation also depends smoothly on the tilt in operator norm. -/
theorem contDiffAt_inverseSpineRotationCLM :
    ContDiffAt ℝ ∞ (inverseSpineRotationCLM (d := d) (n := n)) 0 := by
  let F := ContinuousLinearMap.fst ℝ (Vec d) (Vec n)
  let S := ContinuousLinearMap.snd ℝ (Vec d) (Vec n)
  have ht := (tiltTranspose (n := n) (d := d)).contDiff.contDiffAt (x := 0) (n := ∞)
  have hU : ContDiffAt ℝ ∞ (fun L : Vec n →L[ℝ] Vec d => (rotationBlock L).comp (F - L.comp S)) 0 :=
    contDiffAt_rotationBlock.clm_comp (contDiffAt_const.sub (contDiffAt_id.clm_comp contDiffAt_const))
  have hV : ContDiffAt ℝ ∞ (fun L : Vec n →L[ℝ] Vec d =>
      (rotationBlock (tiltTranspose L)).comp ((tiltTranspose L).comp F + S)) 0 :=
    contDiffAt_rotationBlock_transpose.clm_comp ((ht.clm_comp contDiffAt_const).add contDiffAt_const)
  exact (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp _
    (hU.prodMk hV)

/-- Undoing the rotation recovers both transverse and axial coordinates. -/
@[simp] theorem inverseSpineRotation_spineRotation (L : Vec n →L[ℝ] Vec d) (p : Vec d × Vec n) :
    inverseSpineRotation L (spineRotation L p) = p := by
  apply Prod.ext
  · exact horizontalStraighteningMap_spineRotation L p
  · let M := Matrix.toEuclideanLin.symm L.toLinearMap
    let N := M.conjTranspose.toEuclideanLin
    let u := (gramInvSqrt M).toEuclideanLin p.1
    let v := (gramInvSqrt M.conjTranspose).toEuclideanLin p.2
    change (gramInvSqrt M.conjTranspose).toEuclideanLin (N (u + L v) + (v - N u)) = p.2
    rw [N.map_add, show N u + N (L v) + (v - N u) = v + N (L v) by abel]
    have hs := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => (Matrix.toLpLin 2 2 B) p.2)
      (gramInvSqrt_sandwich M.conjTranspose)
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.toLpLin_mul_same, map_add,
      Matrix.toLpLin_one, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      v, N, M, Matrix.toEuclideanLin, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe] using hs

/-- Rotating the aligned coordinates back recovers the original point. -/
@[simp] theorem spineRotation_inverseSpineRotation (L : Vec n →L[ℝ] Vec d) (p : Vec d × Vec n) :
    spineRotation L (inverseSpineRotation L p) = p := by
  have hleft : Function.LeftInverse (inverseSpineRotation L) (spineRotationCLM L) := by
    intro q
    rw [spineRotationCLM_apply, inverseSpineRotation_spineRotation]
  have hsurj : Function.Surjective (spineRotationCLM L).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hleft.injective
  obtain ⟨q, rfl⟩ := hsurj p
  change spineRotation L (inverseSpineRotation L (spineRotationCLM L q)) = spineRotationCLM L q
  simp only [spineRotationCLM_apply, inverseSpineRotation_spineRotation]

end

end Schauder.Analyticity
