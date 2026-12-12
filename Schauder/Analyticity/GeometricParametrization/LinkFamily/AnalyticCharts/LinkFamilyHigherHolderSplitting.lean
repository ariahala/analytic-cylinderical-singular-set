import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderSpaces
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureSplitting

/-! # The angular splitting in the higher Hölder spaces -/

namespace Schauder.Analyticity

open TauCeti
open scoped NNReal

noncomputable section

set_option maxHeartbeats 850000

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}
open private degreeOneBasis degreeOneBasisField from Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneLift

/-- The angular degree-one subspace is represented in every normal chart Hölder space. -/
def linkDegreeOneChartHolderInclusionL (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hα : α ≤ 1) (m : ℕ) :
    ↥(linkDegreeOneSubspace A k) →L[ℝ] linkNormalChartHolderSpace C m α :=
  (degreeOneBasis hsphere k).constrL fun i =>
    let v := degreeOneBasisField hsphere k i
    contDiffNormalChartHolderField C hα m v.val fun j => v.property j (m + 1)

/-- The higher and lower Hölder inclusions use the same normalized basis of fields. -/
theorem linkHigherHolderHeightInclusionL_degreeOne (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hα : α ≤ 1) (n : ℕ)
    (b : ↥(linkDegreeOneSubspace A k)) :
    linkHigherHolderHeightInclusionL C hα n (linkDegreeOneChartHolderInclusionL C hsphere k hα (2 + n) b) =
      linkDegreeOneHolderInclusion C hsphere k hα b := by
  let I := linkHigherHolderHeightInclusionL C hα n
  let J := linkDegreeOneChartHolderInclusionL C hsphere k hα (2 + n)
  let L := linkDegreeOneHolderInclusion C hsphere k hα
  have h : (I.comp J).toLinearMap = L.toLinearMap := by
    apply (degreeOneBasis hsphere k).ext
    intro i
    change I (J (degreeOneBasis hsphere k i)) = L (degreeOneBasis hsphere k i)
    dsimp only [J, L, linkDegreeOneChartHolderInclusionL, linkDegreeOneHolderInclusion]
    rw [Module.Basis.constrL_basis, Module.Basis.constrL_basis]
    apply Subtype.ext
    funext j
    apply CkHolderSpaceOn.ext
    intro p
    change (linkNormalChartHolderInclusionL C hα 2 n _).val j p = _
    rw [linkNormalChartHolderInclusionL_apply, contDiffNormalChartHolderField_apply,
      smoothLinkHolderHeight_apply]
  exact DFunLike.congr_fun h b

/-- The curvature-space embedding sends the higher degree-one lift to its
usual order-zero representative on the compact cores. -/
theorem linkNormalChartHolderToCurvatureL_degreeOne (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hα : α ≤ 1) (m : ℕ)
    (b : ↥(linkDegreeOneSubspace A k)) :
    linkNormalChartHolderToCurvatureL C hα m (linkDegreeOneChartHolderInclusionL C hsphere k hα m b) =
      holderHeightToCurvatureL C hα (linkDegreeOneHolderInclusion C hsphere k hα b) := by
  let I := linkNormalChartHolderToCurvatureL C hα m
  let J := linkDegreeOneChartHolderInclusionL C hsphere k hα m
  let L := (holderHeightToCurvatureL C hα).comp (linkDegreeOneHolderInclusion C hsphere k hα)
  have h : (I.comp J).toLinearMap = L.toLinearMap := by
    apply (degreeOneBasis hsphere k).ext
    intro i
    change I (J (degreeOneBasis hsphere k i)) = L (degreeOneBasis hsphere k i)
    dsimp only [J, L, linkDegreeOneChartHolderInclusionL, linkDegreeOneHolderInclusion,
      ContinuousLinearMap.comp_apply]
    rw [Module.Basis.constrL_basis, Module.Basis.constrL_basis]
    apply Subtype.ext
    funext j
    apply HolderSpace.ext
    intro p
    change (linkNormalChartHolderToCurvatureL C hα m _).val j p = _
    rw [linkNormalChartHolderToCurvatureL_apply, holderHeightToCurvatureL_apply,
      contDiffNormalChartHolderField_apply, smoothLinkHolderHeight_apply]
  exact DFunLike.congr_fun h b

/-- The degree-one coordinate of a higher Hölder height is its original
normalized angular coordinate. -/
def higherHolderHeightDegreeOneL (C : AnnularChartCover A) (hα : α ≤ 1) (k n : ℕ) :
    linkNormalChartHolderSpace C (2 + n) α →L[ℝ] ↥(linkDegreeOneSubspace A k) :=
  (holderHeightDegreeOneL C hα k).comp (linkHigherHolderHeightInclusionL C hα n)

/-- The degree-one coordinate of a higher Hölder curvature is its original
normalized angular coordinate. -/
def higherHolderCurvatureDegreeOneL (C : AnnularChartCover A) (hα : α ≤ 1) (k m : ℕ) :
    linkNormalChartHolderSpace C m α →L[ℝ] ↥(linkDegreeOneSubspace A k) :=
  (holderCurvatureDegreeOneL C α k).comp (linkNormalChartHolderToCurvatureL C hα m)

/-- The inclusion of higher complementary heights into the original complement. -/
def higherHolderHeightComplementInclusionL (C : AnnularChartCover A) (hα : α ≤ 1) (k n : ℕ) :
    (higherHolderHeightDegreeOneL C hα k n).ker →L[ℝ] (holderHeightDegreeOneL C hα k).ker :=
  ((linkHigherHolderHeightInclusionL C hα n).comp
    (higherHolderHeightDegreeOneL C hα k n).ker.subtypeL).codRestrict _ fun x => x.property

/-- The restriction of higher complementary curvature to the original complement. -/
def higherHolderCurvatureComplementInclusionL (C : AnnularChartCover A) (hα : α ≤ 1) (k m : ℕ) :
    (higherHolderCurvatureDegreeOneL C hα k m).ker →L[ℝ] (holderCurvatureDegreeOneL C α k).ker :=
  ((linkNormalChartHolderToCurvatureL C hα m).comp
    (higherHolderCurvatureDegreeOneL C hα k m).ker.subtypeL).codRestrict _ fun x => x.property

private def chartComplementL {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (π : S →L[ℝ] E) (I : E →L[ℝ] S)
    (hπ : ∀ b, π (I b) = b) : S →L[ℝ] π.ker :=
  (ContinuousLinearMap.id ℝ S - I.comp π).codRestrict π.ker fun u => by
    change π (u - I (π u)) = 0
    rw [map_sub, hπ, sub_self]

private theorem chartComplementL_apply {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (π : S →L[ℝ] E) (I : E →L[ℝ] S)
    (hπ : ∀ b, π (I b) = b) (u : S) : (chartComplementL π I hπ u).val = u - I (π u) := rfl

/-- Remove the same degree-one component from each higher Hölder curvature. -/
def higherHolderCurvatureComplementL (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (k m : ℕ) :
    linkNormalChartHolderSpace C m α →L[ℝ] (higherHolderCurvatureDegreeOneL C hα k m).ker :=
  @chartComplementL ↥(linkNormalChartHolderSpace C m α) ↥(linkDegreeOneSubspace A k)
    (Submodule.normedAddCommGroup _) (Submodule.normedSpace _)
    (Submodule.normedAddCommGroup _) (Submodule.normedSpace _) (higherHolderCurvatureDegreeOneL C hα k m)
    (linkDegreeOneChartHolderInclusionL C hsphere k hα m) (fun b => by
      change holderCurvatureDegreeOneL C α k (linkNormalChartHolderToCurvatureL C hα m
        (linkDegreeOneChartHolderInclusionL C hsphere k hα m b)) = b
      rw [linkNormalChartHolderToCurvatureL_degreeOne, holderCurvatureDegreeOneL_heightToCurvature,
        holderHeightDegreeOneL_inclusion])

private theorem map_chartComplement {S S' E : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup S'] [NormedSpace ℝ S']
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : S' →L[ℝ] S) (P : S →L[ℝ] E) (P' : S' →L[ℝ] E) (I : E →L[ℝ] S) (I' : E →L[ℝ] S')
    (hI : ∀ b, J (I' b) = I b) (hP : ∀ u, P' u = P (J u)) (u : S') :
    J (u - I' (P' u)) = J u - I (P (J u)) := by
  rw [map_sub, hI, hP]

/-- The same finite-rank projection is removed before and after the
restriction to the original Hölder curvature space. -/
theorem higherHolderCurvatureComplementL_comm (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (k m : ℕ) (u : linkNormalChartHolderSpace C m α) :
    higherHolderCurvatureComplementInclusionL C hα k m (higherHolderCurvatureComplementL C hsphere hα k m u) =
      holderCurvatureComplementL C hsphere hα k (linkNormalChartHolderToCurvatureL C hα m u) := by
  apply Subtype.ext
  have h (x : (higherHolderCurvatureDegreeOneL C hα k m).ker) :
      (higherHolderCurvatureComplementInclusionL C hα k m x).val =
        linkNormalChartHolderToCurvatureL C hα m x.val := rfl
  rw [h, higherHolderCurvatureComplementL, chartComplementL_apply]
  let J := linkNormalChartHolderToCurvatureL C hα m
  let P := holderCurvatureDegreeOneL C α k
  let P' := higherHolderCurvatureDegreeOneL C hα k m
  let I := (holderHeightToCurvatureL C hα).comp (linkDegreeOneHolderInclusion C hsphere k hα)
  let I' := linkDegreeOneChartHolderInclusionL C hsphere k hα m
  have hmap := @map_chartComplement
    ↥(linkNormalHolderCurvatureSpace C α) ↥(linkNormalChartHolderSpace C m α) ↥(linkDegreeOneSubspace A k)
    (Submodule.normedAddCommGroup _) (Submodule.normedSpace _)
    (Submodule.normedAddCommGroup _) (Submodule.normedSpace _)
    (Submodule.normedAddCommGroup _) (Submodule.normedSpace _) J P P' I I'
    (linkNormalChartHolderToCurvatureL_degreeOne C hsphere k hα m) (fun _ => rfl) u
  exact hmap.trans (holderCurvatureComplementL_apply C hsphere hα k (J u)).symm


/-- The higher angular projection is a left inverse of the higher normalized lift. -/
theorem higherHolderHeightDegreeOneL_inclusion (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (k n : ℕ)
    (b : ↥(linkDegreeOneSubspace A k)) :
    higherHolderHeightDegreeOneL C hα k n
      (linkDegreeOneChartHolderInclusionL C hsphere k hα (2 + n) b) = b := by
  change holderHeightDegreeOneL C hα k (linkHigherHolderHeightInclusionL C hα n
    (linkDegreeOneChartHolderInclusionL C hsphere k hα (2 + n) b)) = b
  rw [linkHigherHolderHeightInclusionL_degreeOne, holderHeightDegreeOneL_inclusion]

/-- Forgetting higher regularity is injective on the complementary heights. -/
theorem higherHolderHeightComplementInclusionL_injective (C : AnnularChartCover A)
    (hα : α ≤ 1) (k n : ℕ) : Function.Injective (higherHolderHeightComplementInclusionL C hα k n) := by
  intro u v huv
  apply Subtype.ext
  apply linkHigherHolderHeightInclusionL_injective C hα n
  exact congrArg Subtype.val huv

/-- Restricting to the compact cores is injective on the higher complementary curvature. -/
theorem higherHolderCurvatureComplementInclusionL_injective (C : AnnularChartCover A)
    (hα : α ≤ 1) (k m : ℕ) : Function.Injective (higherHolderCurvatureComplementInclusionL C hα k m) := by
  intro u v huv
  apply Subtype.ext
  apply linkNormalChartHolderToCurvatureL_injective C hα m
  exact congrArg Subtype.val huv


end

end Schauder.Analyticity
