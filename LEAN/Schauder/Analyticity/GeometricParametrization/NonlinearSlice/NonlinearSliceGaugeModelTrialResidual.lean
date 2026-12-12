import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersection

/-! The derivative of the model intersection residual in the trial parameters. -/

namespace Schauder.Analyticity

open ContinuousLinearMap

variable {d l n : ℕ} {Γ : Set (Vec d)}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Insert the two trial velocities into the slice parameters. -/
noncomputable def unitAnnulusTrialParameterArgsL (B : Type*) (l d n : ℕ)
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    (Vec d × B) →L[ℝ] UnitAnnulusSliceParameters B l d n :=
  (fst ℝ (Vec d) B).prod (((snd ℝ (Vec d) B).prod 0).prod 0)

@[simp]
theorem unitAnnulusTrialParameterArgsL_apply (t : Vec d × B) :
    unitAnnulusTrialParameterArgsL B l d n t = (t.1, (t.2, 0), 0, 0) :=
  rfl

/-- The chart's parameter insertion leaves the product norm bounded by one. -/
theorem norm_unitAnnulusTrialParameterArgsL_le_one :
    ‖unitAnnulusTrialParameterArgsL B l d n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro t
  rw [unitAnnulusTrialParameterArgsL_apply]
  simp only [Prod.norm_def, norm_zero, max_self, max_eq_left (norm_nonneg t.2), one_mul, le_refl]

/-- The trial variables enter the chart equation affinely at fixed physical
reference angle, radius and spine point. -/
theorem hasFDerivAt_unitAnnulusTrialParameterInsert
    (p : Vec l) (r : ℝ) (y : Vec n) (t : Vec d × B) :
    HasFDerivAt (fun w : Vec d × B => (w.1, (w.2, p), r, y))
      (unitAnnulusTrialParameterArgsL B l d n) t := by
  let P := unitAnnulusTrialParameterArgsL B l d n
  have hP : HasFDerivAt (fun w : Vec d × B => (w.1, (w.2, (0 : Vec l)), (0 : ℝ), (0 : Vec n))) P t :=
    P.hasFDerivAt
  simpa only [Prod.mk_add_mk, zero_add, add_zero] using
    hP.add_const ((0 : Vec d), ((0 : B), p), r, y)

/-- Insertion of translation and link-label velocities, with the reference
angle, radius, spine point and solved position fixed. -/
noncomputable def unitAnnulusTrialResidualArgsL
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l) (B : Type*) (n : ℕ)
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    (Vec d × B) →L[ℝ] (UnitAnnulusSliceParameters B l d n × UnitAnnulusSliceUnknowns A i p₀) :=
  (unitAnnulusTrialParameterArgsL B l d n).prod 0

@[simp]
theorem unitAnnulusTrialResidualArgsL_apply
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l) (t : Vec d × B) :
    unitAnnulusTrialResidualArgsL A i p₀ B n t = ((t.1, (t.2, 0), 0, 0), 0) :=
  rfl

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 75000 in
/-- The model trial derivative has a translation block and the radius times
the link velocity. The normal transport term vanishes at zero normal unknown. -/
theorem fderiv_unitAnnulusModelTrialResidual_comp
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l) (r₀ : ℝ) (y₀ : Vec n)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    (hF : DifferentiableAt ℝ
      (unitAnnulusIntersectionResidual A i p₀ Θ T (0 : (ℝ × Vec l × Vec n) → Vec d))
      ((0, (0, p₀), r₀, y₀), (r₀, p₀, 0)))
    (hΘ : DifferentiableAt ℝ (fun b : B => Θ (b, p₀)) 0) :
    (fderiv ℝ
      (unitAnnulusIntersectionResidual A i p₀ Θ T (0 : (ℝ × Vec l × Vec n) → Vec d))
      ((0, (0, p₀), r₀, y₀), (r₀, p₀, 0))).comp (unitAnnulusTrialResidualArgsL A i p₀ B n) =
      -(fst ℝ (Vec d) B + r₀ • (fderiv ℝ (fun b : B => Θ (b, p₀)) 0).comp (snd ℝ (Vec d) B)) := by
  let E := UnitAnnulusSliceParameters B l d n
  let X := UnitAnnulusSliceUnknowns A i p₀
  let e₀ : E := (0, (0, p₀), r₀, y₀)
  let z₀ : X := (r₀, p₀, 0)
  let F₀ := unitAnnulusIntersectionResidual A i p₀ Θ T (0 : (ℝ × Vec l × Vec n) → Vec d)
  let L := unitAnnulusTrialResidualArgsL A i p₀ B n
  let insert (t : Vec d × B) : E × X := ((t.1, (t.2, p₀), r₀, y₀), z₀)
  let direction (b : B) : Vec d := Θ (b, p₀)
  let value := r₀ • (A.param i p₀).val
  have hInsert : HasFDerivAt insert L (0 : Vec d × B) :=
    (hasFDerivAt_unitAnnulusTrialParameterInsert p₀ r₀ y₀ (0 : Vec d × B)).prodMk
      (hasFDerivAt_const z₀ (0 : Vec d × B))
  have hComposed : HasFDerivAt (fun t => F₀ (insert t)) ((fderiv ℝ F₀ (e₀, z₀)).comp L) 0 :=
    HasFDerivAt.comp (g := F₀) (f := insert) 0 hF.hasFDerivAt hInsert
  have hFormula : (fun t => F₀ (insert t)) =
      fun t => value - (t.1 + r₀ • direction t.2) := by
    funext t
    simp [F₀, insert, z₀, unitAnnulusIntersectionResidual, value, direction]
  have hDirection : HasFDerivAt (fun t : Vec d × B => direction t.2)
      ((fderiv ℝ direction 0).comp (snd ℝ (Vec d) B)) 0 :=
    HasFDerivAt.comp (g := direction) (f := Prod.snd) 0 hΘ.hasFDerivAt (snd ℝ (Vec d) B).hasFDerivAt
  have hModel := ((fst ℝ (Vec d) B).hasFDerivAt.add (hDirection.const_smul r₀)).const_sub value
  rw [hFormula] at hComposed
  exact hComposed.unique hModel

theorem fderiv_unitAnnulusModelTrialResidual_apply
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l) (r₀ : ℝ) (y₀ : Vec n)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    (hF : DifferentiableAt ℝ
      (unitAnnulusIntersectionResidual A i p₀ Θ T (0 : (ℝ × Vec l × Vec n) → Vec d))
      ((0, (0, p₀), r₀, y₀), (r₀, p₀, 0)))
    (hΘ : DifferentiableAt ℝ (fun b : B => Θ (b, p₀)) 0) (c : Vec d) (b : B) :
    fderiv ℝ
      (unitAnnulusIntersectionResidual A i p₀ Θ T (0 : (ℝ × Vec l × Vec n) → Vec d))
      ((0, (0, p₀), r₀, y₀), (r₀, p₀, 0)) ((c, (b, 0), 0, 0), 0) =
      -(c + r₀ • (fderiv ℝ (fun b : B => Θ (b, p₀)) 0) b) :=
  congrArg (fun L : (Vec d × B) →L[ℝ] Vec d => L (c, b))
    (fderiv_unitAnnulusModelTrialResidual_comp A i p₀ r₀ y₀ Θ T hF hΘ)

end Schauder.Analyticity
