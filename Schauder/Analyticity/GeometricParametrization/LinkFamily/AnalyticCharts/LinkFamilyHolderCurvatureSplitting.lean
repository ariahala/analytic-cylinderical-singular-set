import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyGlobalHolderCurvatureDerivative
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneLift
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection

/-! # The angular splitting of the Hölder curvature equation

The degree-one lift splits the Hölder height space. Its Jacobi eigenvalue
cancels the shift in the geometric curvature derivative in cone dimension
one more than the link dimension. -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal Topology

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}
variable (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1)

include hsphere in
/-- The geometric angular coordinate of an encoded smooth section is its normalized parameter. -/
theorem normalizedLinkParameter_iff_smoothLinkHolderHeight (k : ℕ) (v : SmoothNormalSection A)
    (b : ↥(linkDegreeOneSubspace A k)) :
    normalizedLinkParameter A k v b ↔
      holderHeightDegreeOneL C hα k (smoothLinkHolderHeight C hα v) = b :=
  normalizedLinkParameter_iff_holderHeightDegreeOneL C hsphere hα _ v
    (fun j p => (smoothLinkHolderHeight_apply C hα v j p).symm) b

/-- The angular coordinate of the degree-one Hölder lift is its original parameter. -/
theorem holderHeightDegreeOneL_inclusion (k : ℕ) (b : ↥(linkDegreeOneSubspace A k)) :
    holderHeightDegreeOneL C hα k (linkDegreeOneHolderInclusion C hsphere k hα b) = b :=
  linkDegreeOneHolderProjection_inclusion C hsphere k hα _ (fun v c =>
    (normalizedLinkParameter_iff_smoothLinkHolderHeight C hsphere hα k v c).mp) b

/-- Remove the smooth degree-one component of a Hölder curvature field. -/
def holderCurvatureComplementL (k : ℕ) :
    linkNormalHolderCurvatureSpace C α →L[ℝ] (holderCurvatureDegreeOneL C α k).ker :=
  let π := holderCurvatureDegreeOneL C α k
  let I := (holderHeightToCurvatureL C hα).comp (linkDegreeOneHolderInclusion C hsphere k hα)
  (ContinuousLinearMap.id ℝ _ - I.comp π).codRestrict π.ker fun u => by
    change π (u - I (π u)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (holderHeightDegreeOneL_inclusion C hsphere hα k (π u)).symm

theorem holderCurvatureComplementL_apply (k : ℕ) (u : linkNormalHolderCurvatureSpace C α) :
    (holderCurvatureComplementL C hsphere hα k u).val = u -
      holderHeightToCurvatureL C hα
        (linkDegreeOneHolderInclusion C hsphere k hα (holderCurvatureDegreeOneL C α k u)) := rfl

/-- The complementary projection fixes every field with zero angular coordinate. -/
theorem holderCurvatureComplementL_apply_ker (k : ℕ) (u : (holderCurvatureDegreeOneL C α k).ker) :
    holderCurvatureComplementL C hsphere hα k u.val = u := by
  apply Subtype.ext
  rw [holderCurvatureComplementL_apply, show holderCurvatureDegreeOneL C α k u.val = 0 from u.property,
    map_zero, map_zero, sub_zero]

/-- The actual curvature derivative, restricted in height and projected in
curvature onto the kernels of their angular degree-one projections. -/
def holderComplementaryCurvatureDerivative (k : ℕ)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α) :
    (holderHeightDegreeOneL C hα k).ker →L[ℝ] (holderCurvatureDegreeOneL C α k).ker :=
  ((holderCurvatureComplementL C hsphere hα k).comp (fderiv ℝ M 0)).comp
    (holderHeightDegreeOneL C hα k).ker.subtypeL

/-- On the ball of radius `ε`, a Hölder curvature map agrees in each chart
with the geometric projected curvature of the normal graph. -/
def RepresentsProjectedLinkCurvature (ε : ℝ)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α) : Prop :=
  ∀ V : linkNormalHolderHeightSpace C α, V ∈ ball 0 ε → ∀ v : NormalSection Γ,
    (∀ j (q : C.heightChartOpens j), (v (A.param (C.index j) q)).val = V.val j q) →
    ∀ j (p : C.curvatureChartCore j), (M V).val j p =
      (projectedLinkMeanCurvatureInChart A v (C.index j) p).val

set_option maxHeartbeats 1000000 in
/-- The shift in the curvature derivative cancels the degree-one eigenvalue
when the cone dimension is one more than the link dimension. -/
theorem fderiv_projectedLinkCurvature_degreeOne_inclusion {k : ℕ} (hk : k = l + 1)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M) (b : ↥(linkDegreeOneSubspace A k)) :
    fderiv ℝ M 0 (linkDegreeOneHolderInclusion C hsphere k hα b) = 0 := by
  obtain ⟨v, hv, _, he⟩ := linkDegreeOneHolderInclusion_exists_smooth C hsphere k hα b
  let V := linkDegreeOneHolderInclusion C hsphere k hα b
  have hrep (j : Fin C.count) (p : C.heightChartOpens j) :
      (v.val (A.param (C.index j) p)).val = V.val j p :=
    (smoothLinkHolderHeight_apply C hα v j p).symm.trans
      (congrArg (fun W : linkNormalHolderHeightSpace C α => W.val j p) he)
  apply Subtype.ext
  funext j
  apply HolderSpace.ext
  intro p
  let hp : (p : Vec l) ∈ (A.param (C.index j)).source :=
    (C.good j).2 (closedBall_subset_closedBall
      (le_mul_of_one_le_left (C.good j).1.le (by norm_num)) p.property)
  let q : (A.param (C.index j)).source := ⟨p.val, hp⟩
  have hJet : (fderiv ℝ M 0 V).val j p =
      projectedNormalGraphCurvatureLinearizationOfJet A v.val (C.index j) q :=
    fderiv_projectedMeanCurvature_on_normalHolderSections_apply A C hsphere M hε hM hGeo V v.val hrep j p
  have hJac := hv (C.index j) q
  have hshift : (k : ℝ) - 1 = l := by simp [hk]
  rw [hshift] at hJac
  exact hJet.trans ((projectedNormalGraphCurvatureLinearizationOfJet_eq_shiftedJacobi A hsphere v _ q).trans
    (add_eq_zero_iff_neg_eq.mpr hJac))

end

end Schauder.Analyticity
