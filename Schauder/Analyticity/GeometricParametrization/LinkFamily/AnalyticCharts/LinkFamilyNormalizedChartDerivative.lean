import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.AnalyticLinkFamily
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneLift
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightSection

/-! # The angular L² derivative of the normalized link chart -/

namespace Schauder.Analyticity

open MeasureTheory Set TauCeti
open scoped NNReal

variable {d l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- The derivative of the Hölder-height family at zero gives the inclusion of the
degree-one space in angular L², with the weighted jets of the actual chart heights. -/
theorem hasNormalizedLinkDerivative_of_holderHeight
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1)
    (chart : NormalizedLinkChart A k)
    (V : ↥(linkDegreeOneSubspace A k) → linkNormalHolderHeightSpace C α)
    (hVd : HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα) 0)
    (hheight : ∀ b : chart.domain, (chart.height b).val = holderHeightSection C (V b.val)) :
    hasNormalizedLinkDerivative chart := by
  let J := (holderCurvatureJetL C α).comp (holderHeightToCurvatureL C hα)
  have hjet (U : linkNormalHolderHeightSpace C α) (v : SmoothNormalSection A)
      (hv : v.val = holderHeightSection C U) :
      J U = (smoothLinkSobolev A hsphere 0 v).val := by
    change holderCurvatureJetL C α (holderHeightToCurvatureL C hα U) = _
    apply holderCurvatureJetL_eq_smoothLinkSobolev C hsphere
    intro j q
    rw [holderHeightToCurvatureL_apply, hv]
    exact holderHeightSection_apply C U j (C.coreToHeight j q)
  have hinclusion :
      J.comp (linkDegreeOneHolderInclusion C hsphere k hα) =
        (linkDegreeOneSubspace A k).subtypeL := by
    ext b : 1
    change J (linkDegreeOneHolderInclusion C hsphere k hα b) = b.val
    obtain ⟨v, hEig, hParam, hEnc⟩ :=
      linkDegreeOneHolderInclusion_exists_smooth C hsphere k hα b
    rw [← hEnc, hjet _ v (holderHeightSection_smoothLinkHolderHeight C hα v).symm]
    have hmem : (smoothLinkSobolev A hsphere 0 v).val ∈ linkDegreeOneSubspace A k := by
      change (smoothLinkSobolev A hsphere 0 v).val ∈ (linkDegreeOneSubspace A k : Set _)
      rw [coe_linkDegreeOneSubspace_eq_linkEigenJets A hsphere k]
      exact ⟨v, hEig, ae_smoothLinkSobolev A hsphere v⟩
    have hProj := (normalizedLinkParameter_iff_projection hsphere v b).mp hParam
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨_, hmem⟩ : linkDegreeOneSubspace A k)] at hProj
    exact congrArg Subtype.val hProj
  refine ⟨J ∘ V, fun b t => ?_, ?_⟩
  · change ∀ᵐ p ∂(volume : Measure (Vec l)), (J (V b.val) t) p = _
    rw [hjet (V b.val) (chart.height b) (hheight b)]
    exact ae_smoothLinkSobolev A hsphere (chart.height b) t
  · rw [← hinclusion]
    exact @ContinuousLinearMap.comp_hasFDerivAt
      ℝ _ ↥(linkDegreeOneSubspace A k) _ _ ↥(linkNormalHolderHeightSpace C α) _ _
        (LinkJetL2 A 0) _ _ J V (linkDegreeOneHolderInclusion C hsphere k hα) 0 hVd

end Schauder.Analyticity
