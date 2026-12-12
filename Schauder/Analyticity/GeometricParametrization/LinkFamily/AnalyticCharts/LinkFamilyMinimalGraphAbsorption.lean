import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureSplitting
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphHolderConvergence
import Mathlib.Analysis.Normed.Operator.Banach

/-! # The linear estimate used to absorb the nonlinear curvature error -/

namespace Schauder.Analyticity

open Metric Set
open scoped NNReal

section

variable {S E Y : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A derivative with a boundedly split kernel controls the full height
through the kernel coordinate and the derivative on the complement. -/
theorem exists_split_linear_estimate
    (π : S →L[ℝ] E) (I : E →L[ℝ] S) (hπ : ∀ b, π (I b) = b)
    (D : S →L[ℝ] Y) (hker : ∀ b, D (I b) = 0)
    (hbij : Function.Bijective (D.comp π.ker.subtypeL)) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : S, ‖u‖ ≤ K * (‖π u‖ + ‖D u‖) := by
  have : CompleteSpace π.ker := π.isClosed_ker.completeSpace_coe
  let T := D.comp π.ker.subtypeL
  have hi : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hbij.1
  have hs : T.range = ⊤ := LinearMap.range_eq_top.mpr hbij.2
  let L := ContinuousLinearEquiv.ofBijective T hi hs
  let K := max 1 (max ‖I‖ ‖L.symm.toContinuousLinearMap‖)
  have hI : ‖I‖ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hL : ‖L.symm.toContinuousLinearMap‖ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, zero_lt_one.trans_le (le_max_left _ _), fun u => ?_⟩
  let x : π.ker := ⟨u - I (π u), by change π (u - I (π u)) = 0; rw [map_sub, hπ, sub_self]⟩
  have hDx : L x = D u := by
    change D (u - I (π u)) = D u
    rw [map_sub, hker, sub_zero]
  have hx : ‖x.val‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖D u‖ := by
    change ‖x‖ ≤ _
    simpa only [← hDx, L.symm_apply_apply, ContinuousLinearEquiv.coe_coe] using
      L.symm.toContinuousLinearMap.le_opNorm (D u)
  calc
    ‖u‖ = ‖I (π u) + x.val‖ := by rw [show I (π u) + x.val = u by dsimp [x]; abel]
    _ ≤ ‖I (π u)‖ + ‖x.val‖ := norm_add_le _ _
    _ ≤ ‖I‖ * ‖π u‖ + ‖L.symm.toContinuousLinearMap‖ * ‖D u‖ := add_le_add (I.le_opNorm _) hx
    _ ≤ K * ‖π u‖ + K * ‖D u‖ := add_le_add
      (mul_le_mul_of_nonneg_right hI (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    _ = K * (‖π u‖ + ‖D u‖) := (mul_add _ _ _).symm

private theorem exists_split_comp_estimate {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (π : S →L[ℝ] E) (I : E →L[ℝ] S) (hπ : ∀ b, π (I b) = b)
    (Q : T →L[ℝ] Y) (L : S →L[ℝ] T) (hker : ∀ b, L (I b) = 0)
    (hbij : Function.Bijective ((Q.comp L).comp π.ker.subtypeL)) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : S, ‖u‖ ≤ K * (‖π u‖ + ‖Q (L u)‖) :=
  exists_split_linear_estimate π I hπ (Q.comp L)
    (fun b => (congrArg Q (hker b)).trans Q.map_zero) hbij

end

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

attribute [local irreducible] holderHeightDegreeOneL holderCurvatureDegreeOneL
  linkDegreeOneHolderInclusion holderCurvatureComplementL

set_option cleanup.letToHave false in
/-- The angular coordinate and the complementary part of the shifted Jacobi
derivative control the global Hölder height if that derivative is bijective
on the complementary spaces. The constant is uniform in the height. -/
theorem exists_holderHeight_norm_le_normalization_add_jacobi
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hα : α ≤ 1) {k : ℕ} (hk : k = l + 1)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M)
    (hbij : Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα k M)) :
    ∃ K : ℝ, 0 < K ∧ ∀ V : linkNormalHolderHeightSpace C α,
      ‖V‖ ≤ K * (‖holderHeightDegreeOneL C hα k V‖ +
        ‖holderCurvatureComplementL C hsphere hα k (fderiv ℝ M 0 V)‖) := by
  have : CompleteSpace (linkNormalHolderHeightSpace C α) :=
    (isClosed_linkNormalHolderHeightSpace C α).completeSpace_coe
  have : CompleteSpace (linkNormalHolderCurvatureSpace C α) :=
    (isClosed_linkNormalHolderCurvatureSpace C α).completeSpace_coe
  have : CompleteSpace (holderCurvatureDegreeOneL C α k).ker :=
    (holderCurvatureDegreeOneL C α k).isClosed_ker.completeSpace_coe
  have splitEstimate := exists_split_comp_estimate (S := ↥(linkNormalHolderHeightSpace C α))
    (E := ↥(linkDegreeOneSubspace A k)) (T := ↥(linkNormalHolderCurvatureSpace C α))
    (Y := ↥(holderCurvatureDegreeOneL C α k).ker)
    (π := holderHeightDegreeOneL C hα k) (I := linkDegreeOneHolderInclusion C hsphere k hα)
  have projectedEstimate := splitEstimate (holderHeightDegreeOneL_inclusion C hsphere hα k)
    (holderCurvatureComplementL C hsphere hα k) (fderiv ℝ M 0)
  have complementEstimate := projectedEstimate (fderiv_projectedLinkCurvature_degreeOne_inclusion C hsphere hα hk M hε hM hGeo)
  unfold holderComplementaryCurvatureDerivative at hbij
  have bound := complementEstimate hbij
  exact bound

end Schauder.Analyticity
