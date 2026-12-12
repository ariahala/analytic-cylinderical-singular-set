import Schauder.Analysis.Holder.CoordinateArrayBounds
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceWeightedGaugeFields

/-! # Coordinate norms for angular Sobolev tensors

An angular Sobolev tensor on the base has a finite array of radial and spine
components. The coordinate array is bounded in its sum-of-squares norm by the
multilinear operator norm, with a constant depending only on the base dimension
and tensor order.
-/

namespace Schauder.Analyticity

open scoped BigOperators

variable {n j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate on all radial and spine coordinate tuples, with the `ℓ²` norm on
the resulting fixed array. For an angular Sobolev space `E`, this is the
component realization of its base tensor norm. -/
noncomputable def angularSobolevCoordinateArray (n j : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Point n [×j]→L[ℝ] E) →L[ℝ] PiLp 2 (fun _ : Fin j → Fin (n + 1) => E) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j → Fin (n + 1) => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun I =>
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Point n) E (fun i => coordDir n (I i)))

@[simp] theorem angularSobolevCoordinateArray_apply (F : Point n [×j]→L[ℝ] E)
    (I : Fin j → Fin (n + 1)) :
    angularSobolevCoordinateArray n j E F I = F (fun i => coordDir n (I i)) :=
  rfl

private theorem norm_coordDir (i : Fin (n + 1)) : ‖coordDir n i‖ = 1 := by
  refine Fin.cases ?_ (fun a => ?_) i
  · simp only [coordDir, Fin.cases_zero, radialDir, Prod.norm_mk, norm_one, norm_zero,
      max_eq_left zero_le_one]
  · have h : ‖(EuclideanSpace.single a 1 : Vec n)‖ = 1 := by
      simpa only [EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one a
    simp only [coordDir, Fin.cases_succ, tangentDir, Prod.norm_mk, norm_zero, h,
      max_eq_right zero_le_one]

/-- The number of coordinate tuples bounds the norm of array evaluation. -/
theorem norm_angularSobolevCoordinateArray_le (n j : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖angularSobolevCoordinateArray n j E‖ ≤ ((n + 1 : ℕ) : ℝ) ^ j := by
  apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (Nat.cast_nonneg _) _)
  intro F
  calc
    ‖angularSobolevCoordinateArray n j E F‖ ≤ ∑ I, ‖angularSobolevCoordinateArray n j E F I‖ :=
      norm_piLp_two_le_sum _
    _ ≤ ∑ _I : Fin j → Fin (n + 1), ‖F‖ := by
      refine Finset.sum_le_sum fun I _ => ?_
      simpa only [angularSobolevCoordinateArray_apply, norm_coordDir, Finset.prod_const_one, mul_one]
        using F.le_opNorm (fun i => coordDir n (I i))
    _ = ((n + 1 : ℕ) : ℝ) ^ j * ‖F‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]

/-- Operator-norm control and joint Hölder control transfer to the `ℓ²` array
of all radial and spine coordinate evaluations. -/
theorem AnnularBaseHolderBound.coordinateArray {T : Point n → (Point n [×j]→L[ℝ] E)}
    {α M : ℝ} (h : AnnularBaseHolderBound T α M) :
    AnnularBaseHolderBound (fun e => angularSobolevCoordinateArray n j E (T e))
      α (((n + 1 : ℕ) : ℝ) ^ j * M) := by
  let L := angularSobolevCoordinateArray n j E
  have hL : ‖L‖ ≤ ((n + 1 : ℕ) : ℝ) ^ j := norm_angularSobolevCoordinateArray_le n j E
  have hC : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ j := (norm_nonneg L).trans hL
  refine ⟨fun e he => (L.le_opNorm _).trans
    (mul_le_mul hL (h.1 e he) (norm_nonneg _) hC), ?_⟩
  intro e he e' he'
  change ‖L (T e) - L (T e')‖ ≤ _
  rw [← map_sub, mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul hL (h.2 e he e' he') (norm_nonneg _) hC)

end Schauder.Analyticity
