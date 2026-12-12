import Schauder.Analysis.Holder.CylinderHolderContraction
import Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

/-! Linear maps on weighted derivative arrays and finite sums in cylinder norms. -/

namespace Schauder

open Filter
open scoped ENNReal NNReal Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A target linear map acts simultaneously on all components of an array. -/
def mapCoordinateArrayCLM (I : Type*) [Fintype I] (L : E →L[ℝ] F) :
    PiLp 2 (fun _ : I => E) →L[ℝ] PiLp 2 (fun _ : I => F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => L.comp (PiLp.proj 2 (fun _ : I => E) i))

@[simp]
theorem mapCoordinateArrayCLM_apply {I : Type*} [Fintype I] (L : E →L[ℝ] F)
    (v : PiLp 2 (fun _ : I => E)) (i : I) : mapCoordinateArrayCLM I L v i = L (v i) :=
  rfl

theorem norm_mapCoordinateArrayCLM_le {I : Type*} [Fintype I] (L : E →L[ℝ] F) :
    ‖mapCoordinateArrayCLM I L‖ ≤ ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [mapCoordinateArrayCLM_apply]
  calc
    _ ≤ Real.sqrt (∑ i : I, (‖L‖ * ‖v i‖) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2)
    _ = _ := by
      simp only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg ‖L‖),
        Real.sqrt_sq (norm_nonneg L)]

theorem coordinateArray_sum_apply {I J : Type*} (t : Finset I)
    (u : I → PiLp 2 (fun _ : J => E)) (j : J) :
    (∑ i ∈ t, u i) j = ∑ i ∈ t, u i j :=
  map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : J => E) j) u t

/-- Apply a target linear map to the two-index Hessian array. -/
def mapCoordinateMatrixCLM (I : Type*) [Fintype I] (L : E →L[ℝ] F) :
    PiLp 2 (fun _ : I => PiLp 2 (fun _ : I => E)) →L[ℝ]
      PiLp 2 (fun _ : I => PiLp 2 (fun _ : I => F)) :=
  mapCoordinateArrayCLM I (mapCoordinateArrayCLM I L)

@[simp]
theorem mapCoordinateMatrixCLM_apply {I : Type*} [Fintype I] (L : E →L[ℝ] F)
    (v : PiLp 2 (fun _ : I => PiLp 2 (fun _ : I => E))) (i j : I) :
    mapCoordinateMatrixCLM I L v i j = L (v i j) :=
  rfl

theorem norm_mapCoordinateMatrixCLM_le {I : Type*} [Fintype I] (L : E →L[ℝ] F) :
    ‖mapCoordinateMatrixCLM I L‖ ≤ ‖L‖ :=
  (norm_mapCoordinateArrayCLM_le (mapCoordinateArrayCLM I L)).trans
    (norm_mapCoordinateArrayCLM_le L)

/-- Scalar multiplication by one fixed vector as a linear map. -/
def scalarToModeCLM (v : E) : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight v

@[simp]
theorem scalarToModeCLM_apply (v : E) (a : ℝ) : scalarToModeCLM v a = a • v := rfl

theorem norm_scalarToModeCLM_le (v : E) : ‖scalarToModeCLM v‖ ≤ ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  rw [scalarToModeCLM_apply, norm_smul, mul_comm]

omit [NormedSpace ℝ E] in
theorem cylHolder_finset_sum_le {n : ℕ} {I : Type*}
    (α : ℝ≥0) (R : ℝ) (t : Finset I) (f : I → Point n → E) :
    cylHolder α R (∑ i ∈ t, f i) ≤ ∑ i ∈ t, cylHolder α R (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [cylHolder, cylSup]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (cylHolder_add_le α R _ _).trans (add_le_add le_rfl ih)

omit [NormedSpace ℝ E] in
theorem has_spine_value_finset_sum_zero {n : ℕ} {I : Type*}
    (R : ℝ) (t : Finset I) (f : I → Point n → E) (y : Vec n)
    (h : ∀ i ∈ t, has_spine_value R (f i) y 0) :
    has_spine_value R (∑ i ∈ t, f i) y 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change Tendsto (fun _ : Point n => (0 : E)) (𝓝[cylinder n R] (0, y)) (𝓝 0)
    exact tendsto_const_nhds
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have h₁ := h i (Finset.mem_insert_self i t)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    change Tendsto (fun p => f i p + (∑ j ∈ t, f j) p) (𝓝[cylinder n R] (0, y)) (𝓝 0)
    simpa only [add_zero] using h₁.add h₂

theorem has_spine_value_comp_clm_zero {n : ℕ} (L : E →L[ℝ] F)
    {u : Point n → E} {R : ℝ} {y : Vec n} (h : has_spine_value R u y 0) :
    has_spine_value R (L ∘ u) y 0 := by
  simpa only [has_spine_value, map_zero] using (L.continuous.tendsto 0).comp h

end

end Schauder
