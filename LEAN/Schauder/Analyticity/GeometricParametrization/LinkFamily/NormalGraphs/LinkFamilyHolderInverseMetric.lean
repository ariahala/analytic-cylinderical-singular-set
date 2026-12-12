import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Schauder.Basic
import TauCeti.Analysis.Holder.Algebra

/-! Inverting a regular metric field in the Hölder norm. -/

namespace Schauder.Analyticity

open TauCeti
open scoped BigOperators InnerProductSpace NNReal

noncomputable section

variable {X : Type*} [MetricSpace X] {α : ℝ≥0}

/-- A real Hölder coefficient bounded uniformly away from zero is a unit
in the Hölder algebra. -/
theorem isUnit_holderCoefficient_of_uniform_lower_bound (hα : 0 < α)
    (f : HolderSpace α X ℝ) {δ : ℝ≥0} (hδ : 0 < δ) (hf : ∀ x, (δ : ℝ) ≤ ‖f x‖) :
    IsUnit f := by
  have hδr : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  have hpos (x : X) : 0 < ‖f x‖ := hδr.trans_le (hf x)
  have hne (x : X) : f x ≠ 0 := norm_pos_iff.mp (hpos x)
  let C := nnHolderNorm α (f : X → ℝ)
  have hC : HolderWith C α (f : X → ℝ) := f.memHolder.holderWith
  have hInv : HolderWith (C / δ ^ 2) α (fun x => (f x)⁻¹) := by
    apply holderOnWith_univ.mp
    refine HolderOnWith.of_dist_le fun x _ y _ => ?_
    rw [dist_inv_inv₀ (hne x) (hne y), div_le_iff₀ (mul_pos (hpos x) (hpos y))]
    calc
      dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ) := hC.dist_le x y
      _ = (↑(C / δ ^ 2) : ℝ) * dist x y ^ (α : ℝ) * ((δ : ℝ) * δ) := by
        push_cast
        field_simp [hδr.ne']
      _ ≤ _ := by
        gcongr
        · exact hf x
        · exact hf y
  have hBound (x : X) : ‖(f x)⁻¹‖ ≤ (δ : ℝ)⁻¹ := by
    simpa only [norm_inv, one_div] using one_div_le_one_div_of_le hδr (hf x)
  let invF : HolderSpace α X ℝ := HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (f x)⁻¹)
      (hInv.continuous hα) _ hBound) hInv.memHolder
  have hmul : f * invF = 1 := by
    apply HolderSpace.ext
    intro x
    change f x * (f x)⁻¹ = 1
    exact mul_inv_cancel₀ (hne x)
  have hinvMul : invF * f = 1 := by
    rwa [mul_comm]
  exact ⟨⟨f, invF, hmul, hinvMul⟩, rfl⟩

private theorem analyticAt_holderMatrix_det_of_entries {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix ι ι (HolderSpace α X ℝ)} {z : E}
    (hM : ∀ a b, AnalyticAt ℝ (fun w => M w a b) z) :
    AnalyticAt ℝ (fun w => (M w).det) z := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun a _ => hM (σ a) a)

/-- The inverse metric entries are analytic as Hölder functions wherever
the determinant is uniformly bounded away from zero at the base field. -/
theorem analyticAt_inverseHolderMatrix_apply_of_entries {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix ι ι (HolderSpace α X ℝ)} {z : E}
    (hα : 0 < α) (hM : ∀ a b, AnalyticAt ℝ (fun w => M w a b) z)
    {δ : ℝ≥0} (hδ : 0 < δ) (hdet : ∀ x, (δ : ℝ) ≤ ‖(M z).det x‖) (a b : ι) :
    AnalyticAt ℝ (fun w => (M w)⁻¹ a b) z := by
  have hUnit := isUnit_holderCoefficient_of_uniform_lower_bound hα (M z).det hδ hdet
  have hInv : AnalyticAt ℝ Ring.inverse (M z).det := by
    simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜 := ℝ) hUnit.unit)
  have hDet : AnalyticAt ℝ (fun w => (M w).det) z :=
    analyticAt_holderMatrix_det_of_entries (M := M) hM
  have hRecip : AnalyticAt ℝ (fun w => Ring.inverse (M w).det) z :=
    hInv.comp (f := fun w : E => (M w).det) (x := z) hDet
  have hAdj : AnalyticAt ℝ (fun w => (M w).adjugate a b) z := by
    simp only [Matrix.adjugate_apply]
    apply analyticAt_holderMatrix_det_of_entries
    intro i j
    by_cases h : i = b
    · subst i
      simp only [Matrix.updateRow_self]
      exact analyticAt_const
    · simpa only [Matrix.updateRow_apply, ite_eq_right h] using hM i j
  simpa only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Pi.mul_apply] using! hRecip.mul hAdj

/-- In the invertible region, evaluation of the inverse Hölder matrix is
the inverse of the evaluated matrix. -/
theorem inverseHolderMatrix_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (HolderSpace α X ℝ)) (hdet : IsUnit M.det) (x : X) (a b : ι) :
    (M⁻¹ a b) x = (M.map (HolderSpace.evalA x))⁻¹ a b := by
  let ev : HolderSpace α X ℝ →+* ℝ := (HolderSpace.evalA x).toRingHom
  have hInv : (Ring.inverse M.det) x = Ring.inverse (M.map ev).det :=
    (hdet.map_ringInverse ev).trans (congrArg Ring.inverse (ev.map_det M))
  have hAdj : M.adjugate a b x = (M.map ev).adjugate a b :=
    congrArg (fun N : Matrix ι ι ℝ => N a b) (ev.map_adjugate M)
  change (M⁻¹ a b) x = (M.map ev)⁻¹ a b
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, HolderSpace.mul_apply, hInv, hAdj]

/-- On a nonempty compact chart, a nowhere vanishing determinant supplies
the uniform bound required for analytic inversion in the Hölder norm. -/
theorem analyticAt_inverseHolderMatrix_apply_of_pointwise_det_ne_zero {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompactSpace X] [Nonempty X] {M : E → Matrix ι ι (HolderSpace α X ℝ)} {z : E}
    (hα : 0 < α) (hM : ∀ a b, AnalyticAt ℝ (fun w => M w a b) z)
    (hdet : ∀ x, (M z).det x ≠ 0) (a b : ι) :
    AnalyticAt ℝ (fun w => (M w)⁻¹ a b) z := by
  have hCont : Continuous (fun x => ‖(M z).det x‖) := (M z).det.continuous.norm
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hCont.continuousOn
  refine analyticAt_inverseHolderMatrix_apply_of_entries hα hM
    (δ := ‖(M z).det x₀‖₊) ?_ (fun x => hx₀ (Set.mem_univ x)) a b
  exact NNReal.coe_pos.mp (norm_pos_iff.mpr (hdet x₀))

/-- Gram coefficients of bounded Hölder chart tangent vectors. -/
def holderChartGram {l d : ℕ} (V : Fin l → HolderSpace α X (Vec d)) :
    Matrix (Fin l) (Fin l) (HolderSpace α X ℝ) :=
  fun a b => (innerSL ℝ (E := Vec d)).compHolder₂ (V a) (V b)

/-- Evaluating the Hölder Gram field gives the Gram matrix of the
pointwise tangent vectors. -/
theorem holderChartGram_map_eval {l d : ℕ} (V : Fin l → HolderSpace α X (Vec d)) (x : X) :
    (holderChartGram V).map (HolderSpace.evalA x) = Matrix.gram ℝ (fun a => V a x) := by
  ext a b
  simp [holderChartGram]
  exact innerSL_apply_apply ℝ (V a x) (V b x)

/-- Inverse metric entries are analytic in Hölder chart tangent vectors
near a regular field on a compact chart. -/
theorem analyticAt_inverseHolderChartGram_apply {l d : ℕ} [CompactSpace X] [Nonempty X]
    (hα : 0 < α) (V : Fin l → HolderSpace α X (Vec d))
    (hV : ∀ x : X, (Matrix.gram ℝ (fun a => V a x)).det ≠ 0) (a b : Fin l) :
    AnalyticAt ℝ (fun W : Fin l → HolderSpace α X (Vec d) => (holderChartGram W)⁻¹ a b) V := by
  apply analyticAt_inverseHolderMatrix_apply_of_pointwise_det_ne_zero (M := holderChartGram) hα _ _ a b
  · intro j k
    let e (i : Fin l) : (Fin l → HolderSpace α X (Vec d)) →L[ℝ] HolderSpace α X (Vec d) :=
      ContinuousLinearMap.proj (R := ℝ) i
    have he (i : Fin l) : AnalyticAt ℝ (fun W : Fin l → HolderSpace α X (Vec d) => W i) V :=
      (e i).analyticAt V
    let innerField := (innerSL ℝ (E := Vec d)).compHolder₂ (α := α) (X := X)
    exact (innerField.analyticAt_bilinear (V j, V k)).comp₂ (he j) (he k)
  · intro x
    have h := (HolderSpace.evalA (α := α) (A := ℝ) x).toRingHom.map_det (holderChartGram V)
    change (holderChartGram V).det x = ((holderChartGram V).map (HolderSpace.evalA x)).det at h
    rw [h, holderChartGram_map_eval]
    exact hV x

end

end Schauder.Analyticity
