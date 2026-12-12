import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonHorizontalStraightening

/-! # Analytic dependence of the horizontal straightening block on the tilt -/

namespace Schauder.Analyticity

open Filter
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

noncomputable section

variable {d n : ℕ}

open private gramInvSqrt from Schauder.Analyticity.Foundations.ModelCone.Cylinders

private theorem gramInvSqrt_eq_inverse_sqrt (M : Matrix (Fin d) (Fin n) ℝ) :
    gramInvSqrt M = Ring.inverse (CFC.sqrt (1 + M * M.conjTranspose)) := by
  let G := 1 + M * M.conjTranspose
  have hG : G.PosDef := Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose M)
  let h := hG.isHermitian
  change gramInvSqrt M = Ring.inverse (CFC.sqrt G)
  rw [← Matrix.nonsing_inv_eq_ringInverse]
  symm
  apply Matrix.inv_eq_left_inv
  rw [CFC.sqrt_eq_real_sqrt G hG.posSemidef.nonneg, cfcₙ_eq_cfc, h.cfc_eq]
  change h.cfc _ * h.cfc Real.sqrt = 1
  simp only [Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]
  rw [← map_one (Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary)]
  congr 1
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hG.eigenvalues_pos i))

private theorem analyticAt_gramInvSqrt :
    AnalyticAt ℝ (gramInvSqrt (d := d) (n := n)) 0 := by
  let R := Matrix (Fin d) (Fin n) ℝ
  let B := Matrix (Fin d) (Fin d) ℝ
  let G (M : R) : B := 1 + M * M.conjTranspose
  have htrans : AnalyticAt ℝ (fun M : R => M.conjTranspose) 0 :=
    (Matrix.transposeLinearEquiv (Fin d) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap.analyticAt 0
  let mul := (mulLinearMap (l := Fin d) (m := Fin n) (n := Fin d) (A := ℝ) ℝ).toContinuousBilinearMap
  have hg : AnalyticAt ℝ G 0 :=
    analyticAt_const.add ((mul.analyticAt_bilinear (0, (0 : R).conjTranspose)).comp₂ analyticAt_id htrans)
  have hg₀ : G 0 = 1 := by
    change (1 : Matrix (Fin d) (Fin d) ℝ) + (0 : Matrix (Fin d) (Fin n) ℝ) *
      (0 : Matrix (Fin d) (Fin n) ℝ).conjTranspose = 1
    rw [Matrix.zero_mul, add_zero]
  have hpos (M : R) : 0 ≤ G M :=
    (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose M)).posSemidef.nonneg
  have ht : Tendsto (fun M : R => CFC.sqrt (G M)) (𝓝 0) (𝓝 1) := by
    have h := (CFC.continuousOn_sqrt (A := B) (G 0) (hpos 0)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt.tendsto, .of_forall hpos⟩)
    simpa only [Function.comp_def, hg₀, CFC.sqrt_one] using h
  have heq := TauCeti.eventually_sqrtNearOne_eq_of_tendsto ht
    (.of_forall fun M => CFC.sqrt_mul_sqrt_self (G M) (hpos M))
  have hroot : AnalyticAt ℝ (fun M : R => TauCeti.sqrtNearOne B (G M)) 0 :=
    (TauCeti.analyticAt_sqrtNearOne (A := B)).comp_of_eq hg hg₀
  have hi : AnalyticAt ℝ (fun M : R => Ring.inverse (TauCeti.sqrtNearOne B (G M))) 0 :=
    (analyticAt_inverse (𝕜 := ℝ) (1 : Bˣ)).comp_of_eq hroot (by simp [hg₀])
  apply hi.congr
  filter_upwards [heq] with M hM
  rw [hM, gramInvSqrt_eq_inverse_sqrt]

/-- The transverse inverse square root in the spine rotation is analytic in the
operator norm near the untilted spine. -/
theorem analyticAt_horizontalStraighteningMap :
    AnalyticAt ℝ (fun L : Vec n →L[ℝ] Vec d => (horizontalStraighteningMap L).toContinuousLinearMap) 0 := by
  let toMat : (Vec n →L[ℝ] Vec d) →ₗ[ℝ] Matrix (Fin d) (Fin n) ℝ :=
    Matrix.toEuclideanLin.symm.toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  let fromMat : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Vec d →L[ℝ] Vec d) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hmat : AnalyticAt ℝ (fun L => toMat L) 0 := toMat.toContinuousLinearMap.analyticAt 0
  have h : AnalyticAt ℝ (fun L => gramInvSqrt (toMat L)) 0 :=
    analyticAt_gramInvSqrt.comp_of_eq hmat (map_zero toMat)
  change AnalyticAt ℝ (fun L => fromMat (gramInvSqrt (toMat L))) 0
  have hf : AnalyticAt ℝ (fun M => fromMat M) (gramInvSqrt (toMat 0)) :=
    fromMat.toContinuousLinearMap.analyticAt _
  exact hf.comp (f := fun L => gramInvSqrt (toMat L)) (x := 0) h

/-- The horizontal straightening block at zero tilt acts as the identity. -/
@[simp] theorem horizontalStraighteningMap_zero :
    horizontalStraighteningMap (0 : Vec n →L[ℝ] Vec d) = LinearMap.id := by
  unfold horizontalStraighteningMap
  rw [gramInvSqrt_eq_inverse_sqrt]
  simp only [ContinuousLinearMap.toLinearMap_zero, map_zero, Matrix.zero_mul, add_zero, CFC.sqrt_one,
    Ring.inverse_one, Matrix.toEuclideanLin, Matrix.toLpLin_one]

/-- Radially normalizing the straightened vector depends analytically on both
the tilt and the vector at every unit model direction. -/
theorem analyticAt_normalize_horizontalStraighteningMap (x : Vec d) (hx : ‖x‖ = 1) :
    AnalyticAt ℝ (fun z : (Vec n →L[ℝ] Vec d) × Vec d =>
      NormedSpace.normalize (horizontalStraighteningMap z.1 z.2)) (0, x) := by
  let D := Vec n →L[ℝ] Vec d
  have h : AnalyticAt ℝ (fun z : D × Vec d => (horizontalStraighteningMap z.1).toContinuousLinearMap)
      (0, x) := analyticAt_horizontalStraighteningMap.comp_of_eq analyticAt_fst rfl
  have hv : AnalyticAt ℝ (fun z : D × Vec d => horizontalStraighteningMap z.1 z.2) (0, x) :=
    ((ContinuousLinearMap.apply ℝ (Vec d)).analyticAt_bilinear _).comp₂ analyticAt_snd h
  exact (analyticAt_sphericalNormalization hx).comp_of_eq hv (by simp)

end

end Schauder.Analyticity
