import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeQuantitativeBounds
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeQuantitativeSolve

/-! The second annular gauge solve from pointwise bounds on the normal field. -/

namespace Schauder.Analyticity

open ContinuousLinearMap Metric Set
open scoped NNReal

variable {l d : ℕ} {Γ : Set (Vec d)} [CompactSpace Γ]

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 90000 in
/-- Uniform pointwise bounds on the center normal field and the trial
derivative suffice to solve the two gauge equations on the prescribed ball. -/
theorem exists_unique_unitAnnulusGaugeZero_of_pointwise_bounds
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} (hk : 2 ≤ k)
    (htranslation : Function.Injective (linkTranslationJetLinear A hsphere))
    (r : ℝ) (hr : 0 < r)
    {R : ℝ} (hR : 0 ≤ R) {q : ℝ≥0} (hq : q < 1)
    {ζ δ : ℝ} (hζ : 0 ≤ ζ) (hδ : 0 ≤ δ)
    (f : (Vec d × ↥(linkDegreeOneSubspace A k)) → C(Γ, Vec d))
    (df : (Vec d × ↥(linkDegreeOneSubspace A k)) →
      C(Γ, (Vec d × ↥(linkDegreeOneSubspace A k)) →L[ℝ] Vec d)) :
    let E := Vec d × ↥(linkDegreeOneSubspace A k)
    let L := unitAnnulusGaugeModelEquiv A hsphere k r htranslation hr
    let P := unitAnnulusGaugeMoments A hsphere k
    let J := linkContinuousJetL A
    let M := fun t : E => P (J (f t))
    let D := fun t : E => P.comp (J.comp (continuousMapPointwiseLinear (df t)))
    let κ := ‖L.symm.toContinuousLinearMap‖ * ‖J‖
    (∀ t ∈ closedBall (0 : E) R, HasFDerivAt M (D t) t) →
    (∀ θ, ‖f 0 θ‖ ≤ ζ) →
    (∀ t ∈ closedBall (0 : E) R, ∀ w : E, ∃ v : SmoothNormalSection A,
      satisfies_link_eigen_equation A ((k : ℝ) - 1) v ∧ normalizedLinkParameter A k v w.2 ∧
        ∀ θ : Γ, ‖df t θ w -
          (-(linkTranslationSection A hsphere w.1).val θ - r • v.val θ).val‖ ≤ δ * ‖w‖) →
    κ * ζ ≤ (1 - (q : ℝ)) * R → κ * δ ≤ (q : ℝ) →
    ∃ t ∈ closedBall (0 : E) R, M t = 0 ∧ ‖t‖ ≤ (κ * ζ) / (1 - (q : ℝ)) ∧
      ∀ t' ∈ closedBall (0 : E) R, M t' = 0 → t' = t := by
  intro E L P J M D κ hM hCenter hNear hResidual hSmall
  have hc : ‖L.symm (M 0)‖ ≤ κ * ζ := by
    calc
      ‖L.symm (M 0)‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖M 0‖ :=
        L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * (‖J‖ * ζ) :=
        mul_le_mul_of_nonneg_left (norm_unitAnnulusContinuousGaugeMoments_le A hsphere k
          (f 0) hζ hCenter) (norm_nonneg L.symm.toContinuousLinearMap)
      _ = κ * ζ := (mul_assoc _ _ _).symm
  have hd (t : E) (ht : t ∈ closedBall (0 : E) R) :
      ‖L.symm.toContinuousLinearMap.comp (D t) - ContinuousLinearMap.id ℝ E‖ ≤ (q : ℝ) := by
    have hId : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ E := by
      apply ContinuousLinearMap.ext
      intro w
      exact L.symm_apply_apply w
    rw [← hId, ← ContinuousLinearMap.comp_sub]
    have hD : ‖D t - L.toContinuousLinearMap‖ ≤ ‖J‖ * δ := by
      change ‖D t - (unitAnnulusGaugeModelEquiv A hsphere k r htranslation hr).toContinuousLinearMap‖
        ≤ ‖J‖ * δ
      rw [unitAnnulusGaugeModelEquiv_toContinuousLinearMap]
      exact norm_unitAnnulusGaugeMomentDerivative_sub_model_le A hmin hsphere hk r (df t)
        hδ (hNear t ht)
    calc
      ‖L.symm.toContinuousLinearMap.comp (D t - L.toContinuousLinearMap)‖
        ≤ ‖L.symm.toContinuousLinearMap‖ * ‖D t - L.toContinuousLinearMap‖ := opNorm_comp_le _ _
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * (‖J‖ * δ) :=
        mul_le_mul_of_nonneg_left hD (norm_nonneg L.symm.toContinuousLinearMap)
      _ = κ * δ := (mul_assoc _ _ _).symm
      _ ≤ (q : ℝ) := hSmall
  obtain ⟨t, ht, hzero, htbound, hUnique⟩ :=
    exists_unique_unitAnnulusGaugeZero_of_preconditioned_derivative M D L hR hq hM
      (hc.trans hResidual) hd
  have hqreal : (q : ℝ) < 1 := by exact_mod_cast hq
  exact ⟨t, ht, hzero, htbound.trans (div_le_div_of_nonneg_right hc (sub_nonneg.mpr hqreal.le)),
    hUnique⟩

end Schauder.Analyticity
