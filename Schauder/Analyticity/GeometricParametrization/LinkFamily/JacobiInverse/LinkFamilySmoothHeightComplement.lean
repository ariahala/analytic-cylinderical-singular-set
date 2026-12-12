import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryResolvent
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySmoothHolderHeight

/-! # The degree-one coordinate of a smooth complementary height -/

namespace Schauder.Analyticity

open scoped InnerProductSpace NNReal

/-- A smooth section whose angular order-zero Sobolev realization is
orthogonal to degree one has zero degree-one coordinate as a Hölder height. -/
theorem holderHeightDegreeOneL_smoothLinkHolderHeight_eq_zero_of_mem_orderZeroComplement
    {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (k : ℕ)
    (U : SmoothNormalSection A)
    (hU : smoothLinkSobolev A hsphere 0 U ∈ (linkDegreeOneOrderZeroSubspace A k)ᗮ) :
    holderHeightDegreeOneL C hα k (smoothLinkHolderHeight C hα U) = 0 := by
  let V := smoothLinkHolderHeight C hα U
  let f := holderHeightToCurvatureL C hα V
  have hrep (j : Fin C.count) (p : C.curvatureChartCore j) :
      (U.val (A.param (C.index j) p)).val = f.val j p := by
    change (U.val (A.param (C.index j) p)).val = (holderHeightToCurvatureL C hα V).val j p
    rw [holderHeightToCurvatureL_apply]
    exact (smoothLinkHolderHeight_apply C hα U j (C.coreToHeight j p)).symm
  change (linkDegreeOneSubspace A k).orthogonalProjectionOnto (holderCurvatureJetL C α f) = 0
  rw [holderCurvatureJetL_eq_smoothLinkSobolev C hsphere f U hrep]
  apply (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := linkDegreeOneSubspace A k)).2
  refine ((linkDegreeOneSubspace A k).mem_orthogonal _).2 fun e he => ?_
  have heJets : e ∈ linkEigenJets A ((k : ℝ) - 1) :=
    coe_linkDegreeOneSubspace_eq_linkEigenJets A hsphere k ▸ he
  obtain ⟨E, _, hE⟩ := heJets
  have heq : (smoothLinkSobolev A hsphere 0 E).val = e := smoothLinkSobolev_eq_of_ae A hsphere E hE
  have hES : smoothLinkSobolev A hsphere 0 E ∈ linkDegreeOneOrderZeroSubspace A k := by
    change (smoothLinkSobolev A hsphere 0 E).val ∈ linkDegreeOneSubspace A k
    rwa [heq]
  rw [← heq]
  change ⟪smoothLinkSobolev A hsphere 0 E, smoothLinkSobolev A hsphere 0 U⟫_ℝ = 0
  exact Submodule.inner_right_of_mem_orthogonal hES hU

end Schauder.Analyticity
