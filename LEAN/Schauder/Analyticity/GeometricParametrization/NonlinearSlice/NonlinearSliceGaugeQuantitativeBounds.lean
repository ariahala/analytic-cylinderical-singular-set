import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeMomentDerivative
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeModelInverse

/-! Quantitative angular moment bounds from pointwise normal estimates. -/

namespace Schauder.Analyticity

open ContinuousLinearMap
open scoped NNReal ContDiff

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Both angular gauge projections are contractions for the product norm. -/
theorem norm_unitAnnulusGaugeMoments_le (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (u : LinkJetL2 A 0) :
    ‖unitAnnulusGaugeMoments A hsphere k u‖ ≤ ‖u‖ := by
  let R := unitAnnulusTranslationMomentSubspace A hsphere
  let : CompleteSpace R := FiniteDimensional.completeSpace ℝ _
  change max ‖R.orthogonalProjectionOnto u‖
    ‖(linkDegreeOneSubspace A k).orthogonalProjectionOnto u‖ ≤ ‖u‖
  exact max_le (R.norm_orthogonalProjectionOnto_apply_le u)
    ((linkDegreeOneSubspace A k).norm_orthogonalProjectionOnto_apply_le u)

variable [CompactSpace Γ]

/-- A pointwise bound on a continuous normal field controls the size of the
two gauge moments. The constant depends only on the fixed angular jet map. -/
theorem norm_unitAnnulusContinuousGaugeMoments_le (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (f : C(Γ, Vec d))
    {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ θ, ‖f θ‖ ≤ δ) :
    ‖unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A f)‖ ≤
      ‖linkContinuousJetL A‖ * δ := by
  have hnorm : ‖f‖ ≤ δ := (ContinuousMap.norm_le f hδ).2 hf
  calc
    ‖unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A f)‖
      ≤ ‖linkContinuousJetL A f‖ := norm_unitAnnulusGaugeMoments_le A hsphere k _
    _ ≤ ‖linkContinuousJetL A‖ * ‖f‖ := (linkContinuousJetL A).le_opNorm f
    _ ≤ ‖linkContinuousJetL A‖ * δ :=
      mul_le_mul_of_nonneg_left hnorm (norm_nonneg (linkContinuousJetL A))

set_option maxHeartbeats 1600000 in
/-- Uniform error in the pointwise normal derivative bounds the operator-norm
error of the angular moment derivative from the exact model blocks. -/
theorem norm_unitAnnulusGaugeMomentDerivative_sub_model_le
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} (hk : 2 ≤ k) (r : ℝ)
    (D : C(Γ, (Vec d × ↥(linkDegreeOneSubspace A k)) →L[ℝ] Vec d))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∀ t : Vec d × ↥(linkDegreeOneSubspace A k), ∃ v : SmoothNormalSection A,
      satisfies_link_eigen_equation A ((k : ℝ) - 1) v ∧ normalizedLinkParameter A k v t.2 ∧
        ∀ θ : Γ, ‖D θ t -
          (-(linkTranslationSection A hsphere t.1).val θ - r • v.val θ).val‖ ≤ δ * ‖t‖) :
    ‖(unitAnnulusGaugeMoments A hsphere k).comp
        ((linkContinuousJetL A).comp (continuousMapPointwiseLinear D)) -
      unitAnnulusGaugeModelL A hsphere k r‖ ≤ ‖linkContinuousJetL A‖ * δ := by
  let P := unitAnnulusGaugeMoments A hsphere k
  let J := linkContinuousJetL A
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg J) hδ)
  intro t
  obtain ⟨v, hEig, hParam, hNear⟩ := hD t
  let translation := linkTranslationSection A hsphere t.1
  let ξ : SmoothNormalSection A := ⟨fun θ => -translation.val θ - r • v.val θ, by
    intro i m
    change ContDiffOn ℝ m
      (fun p : Vec l => -(translation.val (A.param i p)).val - r • (v.val (A.param i p)).val)
      (A.param i).source
    exact (translation.property i m).neg.sub ((v.property i m).const_smul r)⟩
  have hξContinuous : Continuous fun θ : Γ => (ξ.val θ).val := by
    let _ := A.chartedSpace
    exact (SmoothNormalSection.contMDiff_ambient A ξ).continuous
  let ξc : C(Γ, Vec d) := ⟨fun θ => (ξ.val θ).val, hξContinuous⟩
  have hξJet : J ξc = (smoothLinkSobolev A hsphere 0 ξ).val :=
    linkContinuousJetL_eq_smoothLinkSobolev A hsphere ξ ξc (fun _ => rfl)
  have hModel : P (J ξc) = unitAnnulusGaugeModelL A hsphere k r t := by
    rw [hξJet, unitAnnulusGaugeModelL_apply]
    exact unitAnnulusGaugeMoments_of_smoothNormalVariation A hmin hsphere hk r t.1 t.2 v ξ
      hEig hParam (fun _ => rfl)
  let err : C(Γ, Vec d) := continuousMapPointwiseLinear D t - ξc
  have hErr (θ : Γ) : ‖err θ‖ ≤ δ * ‖t‖ := by
    change ‖continuousMapPointwiseLinear D t θ - (ξ.val θ).val‖ ≤ δ * ‖t‖
    rw [continuousMapPointwiseLinear_apply]
    exact hNear θ
  have hDifference :
      (P.comp (J.comp (continuousMapPointwiseLinear D)) -
        unitAnnulusGaugeModelL A hsphere k r) t = P (J err) := by
    change P (J (continuousMapPointwiseLinear D t)) - unitAnnulusGaugeModelL A hsphere k r t =
      P (J (continuousMapPointwiseLinear D t - ξc))
    rw [map_sub, map_sub, hModel]
  rw [hDifference]
  exact (norm_unitAnnulusContinuousGaugeMoments_le A hsphere k err
    (mul_nonneg hδ (norm_nonneg t)) hErr).trans_eq (mul_assoc ‖J‖ δ ‖t‖).symm

end Schauder.Analyticity
