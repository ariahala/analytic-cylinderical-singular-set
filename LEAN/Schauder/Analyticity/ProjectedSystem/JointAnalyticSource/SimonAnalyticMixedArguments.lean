import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighSharpInputs
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedCylinder
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationSmoothedMixed

/-! # The eight weighted derivative arguments of the mixed source -/

namespace Schauder.Analyticity
open TauCeti
open scoped NNReal ENNReal
noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 3000000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
set_option maxRecDepth 1800

private abbrev Row (n : ℕ) (E : Type) := PiLp 2 (fun _ : Fin (n+1) => E)
private abbrev Rows (n : ℕ) (E : Type) := Row n (Row n E)
private abbrev Pair (E F : Type) := WithLp 2 (E × F)

variable {l d k n t s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private abbrev First (A : LinkAtlas l Γ) (n s : ℕ) :=
  Pair (Row n (LinkSobolev A s)) (LinkTensorSobolev A 1 s)
private abbrev Second (A : LinkAtlas l Γ) (n s : ℕ) :=
  Pair (Rows n (LinkSobolev A s)) (Pair (Row n (LinkTensorSobolev A 1 s))
    (Pair (Row n (LinkTensorSobolev A 1 s)) (LinkTensorSobolev A 2 s)))

/-- Pointwise values of the eight summands of the mixed solution seminorm,
in the order used by `cylMinimalXOn`. The nested angular pairs retain their
Euclidean product norms. -/
abbrev SimonMixedArguments (A : LinkAtlas l Γ) (k n s : ℕ) :=
  ((LinkSobolev A s × First A n s) × (Second A n s × Row n (Vec d))) ×
    ((Rows n (Vec d) × ↥(linkDegreeOneSubspace A k)) ×
      (Row n ↥(linkDegreeOneSubspace A k) × Rows n ↥(linkDegreeOneSubspace A k)))

/-- The physical weak trial in weighted derivative coordinates. -/
def SimonWeakTranslationTrial.mixedArguments {R : ℝ} (T : SimonWeakTranslationTrial A k n s R)
    (p : Point n) : SimonMixedArguments A k n s :=
  (((T.divided p, WithLp.toLp 2 (cylGradient T.height p,T.angularGradient p)),
    (WithLp.toLp 2 (weightedHessian T.height p,WithLp.toLp 2 (T.mixedHessian p,
      WithLp.toLp 2 (T.mixedHessian p,T.angularHessian p))),cylGradient T.center p)),
    ((weightedHessian T.center p,T.label p),(rCylGradient T.label p,rSqCylHessian T.label p)))

private theorem pair_bound {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {α : ℝ≥0} {R : ℝ} {u : Point n → E} {v : Point n → F} {B D : ℝ≥0∞}
    (hu : cylHolder α R u ≤ B) (hv : cylHolder α R v ≤ D) :
    cylHolder α R (fun p => (u p,v p)) ≤ B+D :=
  (cylHolder_prod_le α R u v).trans (add_le_add hu hv)

/-- Passing from the sum of the eight field norms to their product field is
bounded independently of the radius and the Hölder exponent. -/
theorem SimonWeakTranslationTrial.cylHolder_mixedArguments_le {R : ℝ}
    (T : SimonWeakTranslationTrial A k n s R) (α : ℝ≥0) :
    cylHolder α R T.mixedArguments ≤ T.mixedSeminorm α := by
  unfold mixedArguments mixedSeminorm cylMinimalXOn
  simp only [cylScaledHolderOn_one_cylinder]
  apply le_trans (pair_bound (pair_bound (pair_bound le_rfl le_rfl) (pair_bound le_rfl le_rfl))
    (pair_bound (pair_bound le_rfl le_rfl) (pair_bound le_rfl le_rfl)))
  exact le_of_eq (by unfold divided; simp only [add_assoc])

open private SharpFields sharpFields from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighSharpInputs
open private fstL2 sndL2 from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationSmoothedMixed

/-- The linear observation selecting the arguments of the local source
from the eight entries of the mixed norm. -/
private def mixedToSharp (A : LinkAtlas l Γ) (k n t : ℕ) :
    SimonMixedArguments A k n (t+3) →L[ℝ] SharpFields A k n t := by
  let X := SimonMixedArguments A k n (t+3)
  let p := (ContinuousLinearMap.fst ℝ _ _ : X →L[ℝ] _)
  let q := (ContinuousLinearMap.snd ℝ _ _ : X →L[ℝ] _)
  let a := (ContinuousLinearMap.fst ℝ _ _).comp p
  let b := (ContinuousLinearMap.snd ℝ _ _).comp p
  let c := (ContinuousLinearMap.fst ℝ _ _).comp q
  let e := (ContinuousLinearMap.snd ℝ _ _).comp q
  let H := (ContinuousLinearMap.fst ℝ _ _).comp b
  let MH := sndL2.comp H
  let low := ((ContinuousLinearMap.snd ℝ _ _).comp c).prod
    (((ContinuousLinearMap.snd ℝ _ _).comp b).prod ((ContinuousLinearMap.fst ℝ _ _).comp e))
  let hess := ((ContinuousLinearMap.fst ℝ _ _).comp c).prod
    (((ContinuousLinearMap.snd ℝ _ _).comp e).prod (fstL2.comp H))
  let grad := ((ContinuousLinearMap.fst ℝ _ _).comp a).prod
    (fstL2.comp ((ContinuousLinearMap.snd ℝ _ _).comp a))
  exact (low.prod (hess.prod grad)).prod ((fstL2.comp MH).prod (sndL2.comp (sndL2.comp MH)))

private theorem mixedToSharp_apply {R : ℝ} (T : SimonWeakTranslationTrial A k n (t+3) R) (p : Point n) :
    mixedToSharp A k n t (T.mixedArguments p) = sharpFields T p := rfl

/-- The Hölder coordinate field of a finite weak triple. -/
def SimonWeakTranslationTrial.holderArguments {R : ℝ} (T : SimonWeakTranslationTrial A k n s R)
    {α : ℝ≥0} (hα : 0 < α) (hT : T.mixedSeminorm α < ⊤) :
    HolderSpace α (JointCylinder n R) (SimonMixedArguments A k n s) :=
  (exists_jointCylinderHolder_of_bound hα T.mixedArguments (T.mixedSeminorm α).toNNReal
    ((T.cylHolder_mixedArguments_le α).trans_eq (ENNReal.coe_toNNReal hT.ne).symm)).choose

theorem SimonWeakTranslationTrial.holderArguments_spec {R : ℝ} (T : SimonWeakTranslationTrial A k n s R)
    {α : ℝ≥0} (hα : 0 < α) (hT : T.mixedSeminorm α < ⊤) :
    (∀ p : JointCylinder n R, T.holderArguments hα hT p = T.mixedArguments p.point) ∧
      ‖T.holderArguments hα hT‖ ≤ 2 * (T.mixedSeminorm α).toReal :=
  (exists_jointCylinderHolder_of_bound hα T.mixedArguments (T.mixedSeminorm α).toNNReal
    ((T.cylHolder_mixedArguments_le α).trans_eq (ENNReal.coe_toNNReal hT.ne).symm)).choose_spec

end
end Schauder.Analyticity
