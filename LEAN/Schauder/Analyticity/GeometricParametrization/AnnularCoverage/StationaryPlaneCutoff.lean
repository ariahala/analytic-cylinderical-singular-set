import Schauder.Analyticity.ProjectedSystem.AreaVariation.StationaryRegularArea
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # The fixed-linear cutoff test for stationary varifolds -/

namespace Schauder.Analyticity

open MeasureTheory
open scoped RealInnerProductSpace

variable {D : ℕ}

/-- The trace of the product of two orthogonal projections is the sum of
the squared projected lengths on an orthonormal basis. This is the tilt
term in the fixed comparison-plane variation. -/
theorem trace_starProjection_comp_starProjection_eq_sum_sq
    (Q P : Submodule ℝ (Vec D)) :
    LinearMap.trace ℝ (Vec D) (Q.starProjection.comp P.starProjection).toLinearMap =
      ∑ i, ‖Q.starProjection (P.starProjection (EuclideanSpace.basisFun (Fin D) ℝ i))‖ ^ 2 := by
  let L : PlaneMatrix D := Q.starProjection.comp P.starProjection
  have hcycle : LinearMap.trace ℝ (Vec D) ((P.starProjection.comp L).toLinearMap) =
      LinearMap.trace ℝ (Vec D) L.toLinearMap := by
    have hcomp : L.comp P.starProjection = L := by
      apply ContinuousLinearMap.ext
      intro x
      change Q.starProjection (P.starProjection (P.starProjection x)) =
        Q.starProjection (P.starProjection x)
      rw [P.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem x)]
    calc
      _ = LinearMap.trace ℝ (Vec D) (L.comp P.starProjection).toLinearMap :=
        LinearMap.trace_comp_comm' L.toLinearMap P.starProjection.toLinearMap
      _ = _ := by rw [hcomp]
  change LinearMap.trace ℝ (Vec D) L.toLinearMap = _
  rw [← hcycle, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin D) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  let e := EuclideanSpace.basisFun (Fin D) ℝ i
  change ⟪e, P.starProjection (Q.starProjection (P.starProjection e))⟫ =
    ‖Q.starProjection (P.starProjection e)‖ ^ 2
  rw [← P.inner_starProjection_left_eq_right,
    real_inner_comm (Q.starProjection (P.starProjection e)) (P.starProjection e)]
  exact Q.re_inner_starProjection_eq_normSq (P.starProjection e)

/-- The projected normal displacement is bounded by the fixed-plane tilt
times the normal height. The squared form is convenient for cutoff tests. -/
theorem norm_sq_starProjection_comp_le_trace_mul_norm_sq
    (Q P : Submodule ℝ (Vec D)) (v : Vec D) :
    ‖P.starProjection (Q.starProjection v)‖ ^ 2 ≤
      LinearMap.trace ℝ (Vec D) (Q.starProjection.comp P.starProjection).toLinearMap *
        ‖Q.starProjection v‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin D) ℝ
  let w := Q.starProjection v
  have hw : Q.starProjection w = w :=
    Q.starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem v)
  have hinner (i : Fin D) :
      ⟪e i, P.starProjection w⟫ = ⟪Q.starProjection (P.starProjection (e i)), w⟫ := by
    rw [← P.inner_starProjection_left_eq_right, Q.inner_starProjection_left_eq_right, hw]
  calc
    ‖P.starProjection w‖ ^ 2 = ∑ i, ⟪e i, P.starProjection w⟫ ^ 2 :=
      (e.sum_sq_inner_right _).symm
    _ ≤ ∑ i, ‖Q.starProjection (P.starProjection (e i))‖ ^ 2 * ‖w‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [hinner, ← mul_pow, ← sq_abs ⟪Q.starProjection (P.starProjection (e i)), w⟫]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (abs_real_inner_le_norm _ _)
    _ = _ := by
      rw [← Finset.sum_mul, trace_starProjection_comp_starProjection_eq_sum_sq]

private theorem trace_fderiv_fixedLinearCutoff (c x : Vec D) (Q P : PlaneMatrix D)
    {φ : Vec D → ℝ} (hφ : ContDiff ℝ 1 φ) :
    LinearMap.trace ℝ (Vec D)
      (((fderiv ℝ (fun y : Vec D => φ y • Q (y - c)) x).comp P).toLinearMap) =
      φ x * LinearMap.trace ℝ (Vec D) (Q.comp P).toLinearMap +
        (fderiv ℝ φ x) (P (Q (x - c))) := by
  have hQ : HasFDerivAt (fun y : Vec D => Q (y-c)) Q x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
      Q.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
  have hscalar : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable (by simp) x).hasFDerivAt
  have hfield := hscalar.smul hQ
  change LinearMap.trace ℝ (Vec D)
    (((fderiv ℝ (φ • (fun y : Vec D => Q (y - c))) x).comp P).toLinearMap) = _
  rw [hfield.fderiv]
  have hsplit : ((φ x • Q.comp P).toLinearMap +
      ((fderiv ℝ φ x).comp P).toLinearMap.smulRight (Q (x-c))) =
      (((φ x • Q + (fderiv ℝ φ x).smulRight (Q (x-c))).comp P).toLinearMap) := by
    apply LinearMap.ext
    intro w
    rfl
  rw [← hsplit, map_add, LinearMap.trace_smulRight]
  change LinearMap.trace ℝ (Vec D) (φ x • (Q.comp P).toLinearMap) +
    (fderiv ℝ φ x) (P (Q (x-c))) = _
  rw [map_smul]
  rfl

/-- A fixed linear map composed with translation and multiplied by a smooth
compactly supported cutoff is an admissible test. The formula can use the
orthogonal projection perpendicular to a comparison plane. -/
theorem Stationary.fixedLinear_cutoff_firstVariation {M : VarifoldMeasure D} (hM : Stationary M)
    (c : Vec D) (Q : PlaneMatrix D) {φ : Vec D → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcompact : HasCompactSupport φ) :
    let f (z : Vec D × PlaneMatrix D) :=
      φ z.1 * LinearMap.trace ℝ (Vec D) (Q.comp z.2).toLinearMap +
        (fderiv ℝ φ z.1) (z.2 (Q (z.1-c)))
    Integrable f M ∧ (∫ z, f z ∂M) = 0 := by
  intro f
  let X (x : Vec D) := φ x • Q (x-c)
  have hx : ContDiff ℝ 1 (fun x : Vec D => x - c) := contDiff_id.sub contDiff_const
  have hX : ContDiff ℝ 1 X := hφ.smul (Q.contDiff.comp hx)
  have hc : HasCompactSupport X := hcompact.smul_right
  have hfun : (fun z : Vec D × PlaneMatrix D =>
      LinearMap.trace ℝ (Vec D) (((fderiv ℝ X z.1).comp z.2).toLinearMap)) = f :=
    funext fun z => trace_fderiv_fixedLinearCutoff c z.1 Q z.2 hφ
  simpa only [hfun] using hM X hX hc

/-- Fixed-linear first variation expressed solely in spatial coordinates
for a multiplicity-one stationary surface. -/
theorem IsMultiplicityOneStationary.fixedLinear_cutoff_firstVariation_weight {N : ℕ}
    {M : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M)
    (c : Vec D) (Q : PlaneMatrix D) {φ : Vec D → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcompact : HasCompactSupport φ) :
    let S := (weight M).support
    let f (x : Vec D) := φ x * LinearMap.trace ℝ (Vec D) (Q.comp (tangentProjection S x)).toLinearMap +
      (fderiv ℝ φ x) (tangentProjection S x (Q (x-c)))
    Integrable f (weight M) ∧ (∫ x, f x ∂(weight M)) = 0 := by
  intro S f
  let X (x : Vec D) := φ x • Q (x-c)
  have hx : ContDiff ℝ 1 (fun x : Vec D => x - c) := contDiff_id.sub contDiff_const
  have hX : ContDiff ℝ 1 X := hφ.smul (Q.contDiff.comp hx)
  have hc : HasCompactSupport X := hcompact.smul_right
  have hfun : (fun x : Vec D =>
      LinearMap.trace ℝ (Vec D) (((fderiv ℝ X x).comp (tangentProjection S x)).toLinearMap)) = f :=
    funext fun x => trace_fderiv_fixedLinearCutoff c x Q (tangentProjection S x) hφ
  have h := hM.firstVariation_regularArea X hX hc
  change IntegrableOn (fun x => LinearMap.trace ℝ (Vec D)
      (((fderiv ℝ X x).comp (tangentProjection S x)).toLinearMap)) (regularSet N S) (hausdorffArea N) ∧
    (∫ x in regularSet N S, LinearMap.trace ℝ (Vec D)
      (((fderiv ℝ X x).comp (tangentProjection S x)).toLinearMap) ∂(hausdorffArea N)) = 0 at h
  rw [hfun] at h
  rw [hM.weight_eq_regularArea]
  exact h

end Schauder.Analyticity
