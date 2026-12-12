import Schauder.PDE.Interior.InteriorBoundedRepresentative
import Schauder.PDE.Interior.InteriorSchauderCutoffGeometry

namespace Schauder

open MeasureTheory
open scoped ContDiff NNReal

/-- A column of the rough cutoff flux is strongly measurable, supported where
the cutoff derivative can be nonzero, and bounded independently of the target dimension. -/
theorem roughCutoffFlux_column_data {n m : ℕ}
    (χ : Vec n → ℝ) (w : Vec n → Vec m) (Bu D : ℝ≥0)
    (hχ : ContDiff ℝ ∞ χ) (hχcompact : HasCompactSupport χ)
    (hw : StronglyMeasurable w) (hwBound : ∀ x, ‖w x‖ ≤ (Bu : ℝ))
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ (D : ℝ)) (i : Fin n) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let B : Vec n → Vec m := fun x => (2 * fderiv ℝ χ x (e i)) • w x
    StronglyMeasurable B ∧ HasCompactSupport B ∧
      tsupport B ⊆ tsupport (fderiv ℝ χ) ∧
      (∀ x, ‖B x‖ ≤ 2 * (D : ℝ) * (Bu : ℝ)) := by
  intro e B
  have hderiv : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have heval : Continuous (fun x => fderiv ℝ χ x (e i)) :=
    hderiv.clm_apply continuous_const
  have hscalar : Continuous (fun x => 2 * fderiv ℝ χ x (e i)) :=
    continuous_const.mul heval
  have hBmeas : StronglyMeasurable B :=
    hscalar.stronglyMeasurable.smul hw
  have hBsupport : Function.support B ⊆ Function.support (fderiv ℝ χ) := by
    intro x hx
    change B x ≠ 0 at hx
    change fderiv ℝ χ x ≠ 0
    intro hzero
    apply hx
    change (2 * fderiv ℝ χ x (e i)) • w x = 0
    simp only [hzero, ContinuousLinearMap.zero_apply, mul_zero, zero_smul]
  have hBtsupport : tsupport B ⊆ tsupport (fderiv ℝ χ) :=
    closure_mono hBsupport
  have hderivSupport : Function.support (fderiv ℝ χ) ⊆ tsupport χ := by
    intro x hx
    change fderiv ℝ χ x ≠ 0 at hx
    by_contra hxχ
    let U : Set (Vec n) := (tsupport χ)ᶜ
    have hU : IsOpen U := isClosed_closure.isOpen_compl
    have hxU : x ∈ U := hxχ
    have hvanish (y : Vec n) (hy : y ∈ U) : χ y = 0 := by
      by_contra hyχ
      exact hy (subset_closure (show y ∈ Function.support χ from hyχ))
    have hconst : HasFDerivWithinAt (fun _ : Vec n => (0 : ℝ))
        (0 : Vec n →L[ℝ] ℝ) U x :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).hasFDerivWithinAt
    have hzero : HasFDerivWithinAt χ (0 : Vec n →L[ℝ] ℝ) U x := by
      refine hconst.congr (fun y hy => ?_) ?_
      · rw [hvanish y hy]
      · rw [hvanish x hxU]
    have hunique : UniqueDiffWithinAt ℝ U x := hU.uniqueDiffWithinAt hxU
    apply hx
    calc
      fderiv ℝ χ x = fderivWithin ℝ χ U x :=
        (fderivWithin_eq_fderiv hunique (hχ.differentiable (by simp) x)).symm
      _ = 0 := hzero.fderivWithin hunique
  have hderivTsupport : tsupport (fderiv ℝ χ) ⊆ tsupport χ :=
    closure_minimal hderivSupport isClosed_closure
  have hBcompact : HasCompactSupport B := by
    change IsCompact (tsupport B)
    exact hχcompact.of_isClosed_subset isClosed_closure (hBtsupport.trans hderivTsupport)
  refine ⟨hBmeas, hBcompact, hBtsupport, ?_⟩
  intro x
  have he : ‖e i‖ = 1 := e.orthonormal.norm_eq_one i
  have happly : ‖fderiv ℝ χ x (e i)‖ ≤ (D : ℝ) := calc
    ‖fderiv ℝ χ x (e i)‖ ≤ ‖fderiv ℝ χ x‖ * ‖e i‖ :=
      (fderiv ℝ χ x).le_opNorm (e i)
    _ = ‖fderiv ℝ χ x‖ := by rw [he, mul_one]
    _ ≤ (D : ℝ) := hD x
  calc
    ‖B x‖ = (2 * ‖fderiv ℝ χ x (e i)‖) * ‖w x‖ := by
      change ‖(2 * fderiv ℝ χ x (e i)) • w x‖ = _
      rw [norm_smul, norm_mul]
      norm_num
    _ ≤ (2 * (D : ℝ)) * (Bu : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left happly (by norm_num)) (hwBound x)
        (norm_nonneg _) (mul_nonneg (by norm_num) D.coe_nonneg)

end Schauder
