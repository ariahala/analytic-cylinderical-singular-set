import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryHolderIsomorphism

/-! # Persistence of the complementary curvature isomorphism -/

namespace Schauder.Analyticity

open Filter Metric
open scoped ContDiff NNReal Topology

private theorem eventually_isInvertible_projected_fderiv
    {S T P Q : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [CompleteSpace S] [CompleteSpace T]
    (p : S →L[ℝ] P) (q : T →L[ℝ] Q) (M : S → T) (project : T →L[ℝ] q.ker)
    (hM : AnalyticAt ℝ M 0)
    (hbij : Function.Bijective ((project.comp (fderiv ℝ M 0)).comp p.ker.subtypeL)) :
    ∀ᶠ W in 𝓝 0, ((project.comp (fderiv ℝ M W)).comp p.ker.subtypeL).IsInvertible := by
  let D (W : S) := (project.comp (fderiv ℝ M W)).comp p.ker.subtypeL
  letI : CompleteSpace p.ker := p.isClosed_ker.completeSpace_coe
  letI : CompleteSpace q.ker := q.isClosed_ker.completeSpace_coe
  have hD₀ : (D 0).IsInvertible := by
    let e := ContinuousLinearEquiv.ofBijective (D 0)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    exact ⟨e, rfl⟩
  have hf : ContinuousAt (fderiv ℝ M) 0 :=
    (hM.contDiffAt (n := 2)).continuousAt_fderiv (by norm_num)
  have hD : ContinuousAt D 0 := (continuousAt_const.clm_comp hf).clm_comp continuousAt_const
  exact hD.tendsto.eventually hD₀.eventually_nhds

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

attribute [local irreducible] holderHeightDegreeOneL holderCurvatureDegreeOneL
  holderCurvatureComplementL

/-- The derivative at a Hölder height, with domain and range restricted to the
fixed complementary spaces of the reference link. -/
noncomputable def holderComplementaryCurvatureDerivativeAt
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (k : ℕ)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    (W : linkNormalHolderHeightSpace C α) :
    (holderHeightDegreeOneL C hα k).ker →L[ℝ] (holderCurvatureDegreeOneL C α k).ker :=
  ((holderCurvatureComplementL C hsphere hα k).comp (fderiv ℝ M W)).comp
    (holderHeightDegreeOneL C hα k).ker.subtypeL

set_option maxHeartbeats 1500000 in
/-- The complementary curvature derivative is invertible throughout one
Hölder height ball about the reference link. -/
theorem AnnularChartCover.exists_ball_holderComplementaryCurvatureDerivativeAt_isInvertible
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hk : k = l + 1)
    (hα : 0 < α) (hα₁ : α < 1)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0) (hGeo : RepresentsProjectedLinkCurvature C ε M) :
    ∃ r : ℝ, 0 < r ∧ ∀ W ∈ ball (0 : linkNormalHolderHeightSpace C α) r,
      (holderComplementaryCurvatureDerivativeAt C hsphere hα₁.le k M W).IsInvertible := by
  let P := holderHeightDegreeOneL C hα₁.le k
  let π := holderCurvatureDegreeOneL C α k
  let Q := holderCurvatureComplementL C hsphere hα₁.le k
  let S := linkNormalHolderHeightSpace C α
  let T := linkNormalHolderCurvatureSpace C α
  let E := linkDegreeOneSubspace A k
  let completeS : CompleteSpace S :=
    (isClosed_linkNormalHolderHeightSpace C α).completeSpace_coe
  let completeT : CompleteSpace T :=
    (isClosed_linkNormalHolderCurvatureSpace C α).completeSpace_coe
  have h₀ : Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα₁.le k M) :=
    (C.bijective_and_norm_le_holderComplementaryCurvatureDerivative
      hsphere k hk hα hα₁ M hε hM hGeo).1
  have hD : ∀ᶠ W in 𝓝 (0 : linkNormalHolderHeightSpace C α),
      (holderComplementaryCurvatureDerivativeAt C hsphere hα₁.le k M W).IsInvertible :=
    @eventually_isInvertible_projected_fderiv ↥S ↥T ↥E ↥E
      (Submodule.normedAddCommGroup S) (Submodule.normedSpace S)
      (Submodule.normedAddCommGroup T) (Submodule.normedSpace T)
      (Submodule.normedAddCommGroup E) (Submodule.normedSpace E)
      (Submodule.normedAddCommGroup E) (Submodule.normedSpace E)
      completeS completeT P π M Q hM h₀
  exact Metric.eventually_nhds_iff_ball.mp hD

end Schauder.Analyticity
