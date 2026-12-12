import Mathlib.Analysis.Analytic.Constructions
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

/-!
# Analytic dependence of the inverse induced metric

The inverse metric in the spherical mean-curvature formula depends
analytically on the coordinate tangent vectors whenever their Gram matrix
is nonsingular. The chart metric agrees with this Gram matrix at the
tuple of coordinate derivatives.
-/

namespace Schauder.Analyticity

open scoped BigOperators InnerProductSpace

private theorem analyticAt_det_of_entries {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : E → Matrix ι ι ℝ} {x : E}
    (hM : ∀ i j, AnalyticAt ℝ (fun y => M y i j) x) :
    AnalyticAt ℝ (fun y => (M y).det) x := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hM (σ i) i)

/-- Matrix inversion is analytic entrywise wherever the determinant is nonzero. -/
theorem analyticAt_inverseMatrix_apply_of_entries {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : E → Matrix ι ι ℝ} {x : E}
    (hM : ∀ i j, AnalyticAt ℝ (fun y => M y i j) x) (hdet : (M x).det ≠ 0) (a b : ι) :
    AnalyticAt ℝ (fun y => (M y)⁻¹ a b) x := by
  have hrecip : AnalyticAt ℝ (fun y => ((M y).det)⁻¹) x :=
    (analyticAt_det_of_entries hM).inv hdet
  have hadj : AnalyticAt ℝ (fun y => (M y).adjugate a b) x := by
    simp only [Matrix.adjugate_apply]
    apply analyticAt_det_of_entries
    intro i j
    by_cases h : i = b
    · subst i
      simp only [Matrix.updateRow_self]
      exact analyticAt_const
    · simpa only [Matrix.updateRow_apply, ite_eq_right h] using hM i j
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    using hrecip.fun_mul hadj

/-- Each inverse Gram entry is analytic in the tangent vectors near a
tuple whose Gram matrix is nonsingular. -/
theorem analyticAt_inverseGram_apply {l d : ℕ} {X : Fin l → Vec d}
    (hX : (Matrix.gram ℝ X).det ≠ 0) (a b : Fin l) :
    AnalyticAt ℝ (fun Y : Fin l → Vec d => (Matrix.gram ℝ Y)⁻¹ a b) X := by
  apply analyticAt_inverseMatrix_apply_of_entries _ hX
  intro i j
  have heval (k : Fin l) : AnalyticAt ℝ (fun Y : Fin l → Vec d => Y k) X :=
    (ContinuousLinearMap.proj (R := ℝ) k : (Fin l → Vec d) →L[ℝ] Vec d).analyticAt X
  have h := ((innerSL ℝ (E := Vec d)).analyticAt_bilinear (X i, X j)).comp₂ (heval i) (heval j)
  exact h.congr (Filter.Eventually.of_forall fun Y => innerSL_apply_apply ℝ (Y i) (Y j))

/-- A regular chart provides a tuple at which the inverse metric entries
depend analytically on the coordinate tangent vectors. -/
theorem analyticAt_inverseChartGram_apply {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (a b : Fin l) :
    AnalyticAt ℝ (fun Y : Fin l → Vec d => (Matrix.gram ℝ Y)⁻¹ a b)
      (fun j => linkChartVector (A.param i) j p) := by
  apply analyticAt_inverseGram_apply
  exact (A.posDef_chartMetric hp).det_pos.ne'

end Schauder.Analyticity
