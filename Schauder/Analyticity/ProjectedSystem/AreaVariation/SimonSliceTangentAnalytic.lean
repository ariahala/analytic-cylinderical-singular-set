import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceTangentVectors
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Analytic dependence of the scaled Simon tangent columns on the slice jets -/

namespace Schauder.Analyticity

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)}
variable {E Z X Y : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem analyticAt_clmApply {z : Z} {F : Z → X →L[ℝ] Y} {f : Z → X}
    (hF : AnalyticAt ℝ F z) (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun t => F t (f t)) z :=
  ((ContinuousLinearMap.apply ℝ (E' := X) Y).flip.analyticAt_bilinear (F z, f z)).comp₂ hF hf

set_option synthInstance.maxHeartbeats 100000 in
/-- The actual base tangent depends analytically on the fiber jet variables
whenever the direction and polar transport are analytic in the label. -/
theorem analyticAt_simonSliceBaseTangent (v : E → NormalSection Γ) (θ : Γ)
    (u : Point n) {β : Z → E} {a q w : Z → Vec d} {t : Z → E} {z : Z}
    (hβ : AnalyticAt ℝ β z) (ha : AnalyticAt ℝ a z) (ht : AnalyticAt ℝ t z)
    (hq : AnalyticAt ℝ q z) (hw : AnalyticAt ℝ w z)
    (hdir : AnalyticAt ℝ (fun b => linkDirection (v b) θ) (β z))
    (htransport : AnalyticAt ℝ (fun b => linkPolarNormalTransportAt (v b) θ) (β z)) :
    AnalyticAt ℝ (fun x => simonSliceBaseTangent v θ (β x) (a x) (t x) (q x) (w x) u) z := by
  have hΘ := (hdir.comp hβ).const_smul (c := u.1)
  have hDΘ := analyticAt_clmApply (hdir.fderiv.comp hβ) ht
  have hDP := analyticAt_clmApply (analyticAt_clmApply (htransport.fderiv.comp hβ) ht) hq
  have hP := analyticAt_clmApply (htransport.comp hβ) hw
  exact ((((ha.add hΘ).add hDΘ).add hDP).add hP).prod analyticAt_const

set_option synthInstance.maxHeartbeats 100000 in
/-- The actual normalized angular tangent depends analytically on the fiber
jets whenever the two angular first jets and transport are analytic in the label. -/
theorem analyticAt_simonSliceAngularTangent (A : LinkAtlas l Γ) (v : E → NormalSection Γ)
    (i : Fin A.count) (x : Vec l) (ξ : Vec l) {β : Z → E} {q w : Z → Vec d} {z : Z}
    (hβ : AnalyticAt ℝ β z) (hq : AnalyticAt ℝ q z) (hw : AnalyticAt ℝ w z)
    (hdir : AnalyticAt ℝ (fun b => fderiv ℝ (fun y => linkDirection (v b) (A.param i y)) x ξ) (β z))
    (htransport : AnalyticAt ℝ (fun b => linkPolarNormalTransportAt (v b) (A.param i x)) (β z))
    (hDtransport : AnalyticAt ℝ (fun b =>
      fderiv ℝ (fun y => linkPolarNormalTransportAt (v b) (A.param i y)) x ξ) (β z)) :
    AnalyticAt ℝ (fun y => simonSliceAngularTangent A v i x (β y) (q y) (w y) ξ :
      Z → Vec d × Vec n) z := by
  have hDΘ := hdir.comp hβ
  have hDP := analyticAt_clmApply (hDtransport.comp hβ) hq
  have hP := analyticAt_clmApply (htransport.comp hβ) hw
  exact ((hDΘ.add hDP).add hP).prod analyticAt_const

end

end Schauder.Analyticity
