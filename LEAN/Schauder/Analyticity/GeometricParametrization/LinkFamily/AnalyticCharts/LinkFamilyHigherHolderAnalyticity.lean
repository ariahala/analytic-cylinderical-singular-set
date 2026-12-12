import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherNormalizedImplicitGraph
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderSplitting
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderGlobalCurvature
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyNearbyComplementaryIsomorphism

/-! # Higher Hölder analyticity of the normalized family -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal ContDiff Topology

noncomputable section

variable {l d k : ℕ} {α : ℝ≥0} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
set_option maxHeartbeats 6500000 in
/-- The stronger Hölder realizations of one normalized family are analytic
on the same open domain once the low complementary solutions satisfy the
higher regularity estimate. The higher curvature germs are the geometric
germs at the respective base heights. -/
theorem analyticOnNhd_higherHolderHeight_of_solution_regular
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) {ε : ℝ}
    (hε : 0 < ε) (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    (hMA : AnalyticOnNhd ℝ M (ball 0 ε)) (hM : RepresentsProjectedLinkCurvature C ε M) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α))
        {U : Set ↥(linkDegreeOneSubspace A k)}, IsOpen U →
        (∀ b ∈ U, holderHeightDegreeOneL C hα k (V b) = b) →
        (∀ b ∈ U, V b ∈ ball 0 ε ∧ ‖V b‖ < r ∧
          isC2MinimalLinkGraph A (holderHeightSection C (V b))) →
        (∀ b ∈ U, ∀ i (m : ℕ), ContDiffOn ℝ m
          (fun q => (holderHeightSection C (V b) (A.param i q)).val) (A.param i).source) →
        (∀ b ∈ U, holderCurvatureComplementL C hsphere hα k (M (V b)) = 0) →
        (∀ b ∈ U, ∀ᶠ W in 𝓝 (V b), holderCurvatureComplementL C hsphere hα k (M W) = 0 →
          W = V (holderHeightDegreeOneL C hα k W)) →
        (∀ b ∈ U, (holderComplementaryCurvatureDerivativeAt C hsphere hα k M (V b)).IsInvertible) →
        (∀ n b, b ∈ U → ∀ (w : (holderHeightDegreeOneL C hα k).ker)
          (f : (higherHolderCurvatureDegreeOneL C hα k n).ker),
          holderComplementaryCurvatureDerivativeAt C hsphere hα k M (V b) w =
            higherHolderCurvatureComplementInclusionL C hα k n f →
          ∃ W, linkHigherHolderHeightInclusionL C hα n W = w.val) →
        ∀ n : ℕ, ∃ V' : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalChartHolderSpace C (2 + n) α),
          AnalyticOnNhd ℝ V' U ∧ ∀ b ∈ U, linkHigherHolderHeightInclusionL C hα n (V' b) = V b := by
  classical
  obtain ⟨r, hr, hCurv⟩ := C.exists_analyticAt_higherHolderCurvature hsphere hα hε M hM
  refine ⟨r, hr, ?_⟩
  intro V U hU hParam hV hSmooth hSol hUnique hIso hReg n
  let E := ↥(linkDegreeOneSubspace A k)
  let S := ↥(linkNormalHolderHeightSpace C α)
  let S' := ↥(linkNormalChartHolderSpace C (2 + n) α)
  let normE : NormedAddCommGroup E := Submodule.normedAddCommGroup (linkDegreeOneSubspace A k)
  let spaceE : NormedSpace ℝ E := Submodule.normedSpace (linkDegreeOneSubspace A k)
  let completeE : CompleteSpace E := inferInstanceAs (CompleteSpace ↥(linkDegreeOneSubspace A k))
  let normS : NormedAddCommGroup S := Submodule.normedAddCommGroup (linkNormalHolderHeightSpace C α)
  let spaceS : NormedSpace ℝ S := Submodule.normedSpace (linkNormalHolderHeightSpace C α)
  let normS' : NormedAddCommGroup S' := Submodule.normedAddCommGroup (linkNormalChartHolderSpace C (2 + n) α)
  let spaceS' : NormedSpace ℝ S' := Submodule.normedSpace (linkNormalChartHolderSpace C (2 + n) α)
  let completeS' : CompleteSpace S' := (isClosed_linkNormalChartHolderSpace C (2 + n) α).completeSpace_coe
  let T := ↥(linkNormalHolderCurvatureSpace C α)
  let _ : NormedAddCommGroup T := Submodule.normedAddCommGroup (linkNormalHolderCurvatureSpace C α)
  let _ : NormedSpace ℝ T := Submodule.normedSpace (linkNormalHolderCurvatureSpace C α)
  let T' := ↥(linkNormalChartHolderSpace C n α)
  let _ : NormedAddCommGroup T' := Submodule.normedAddCommGroup (linkNormalChartHolderSpace C n α)
  let _ : NormedSpace ℝ T' := Submodule.normedSpace (linkNormalChartHolderSpace C n α)
  let π := holderHeightDegreeOneL C hα k
  let π' := higherHolderHeightDegreeOneL C hα k n
  let I := linkDegreeOneHolderInclusion C hsphere k hα
  let I' := linkDegreeOneChartHolderInclusionL C hsphere k hα (2 + n)
  let Q := holderCurvatureComplementL C hsphere hα k
  let Q' := higherHolderCurvatureComplementL C hsphere hα k n
  let i := linkHigherHolderHeightInclusionL C hα n
  let j := higherHolderCurvatureComplementInclusionL C hα k n
  let Yker : Submodule ℝ T := (holderCurvatureDegreeOneL C α k).ker
  let Y := ↥Yker
  let normY : NormedAddCommGroup Y := @Submodule.normedAddCommGroup ℝ T _ _ _ Yker
  let spaceY : NormedSpace ℝ Y := Submodule.normedSpace Yker
  let Yker' : Submodule ℝ T' := (higherHolderCurvatureDegreeOneL C hα k n).ker
  let Y' := ↥Yker'
  let normY' : NormedAddCommGroup Y' := @Submodule.normedAddCommGroup ℝ T' _ _ _ Yker'
  let spaceY' : NormedSpace ℝ Y' := Submodule.normedSpace Yker'
  let completeY' : CompleteSpace Y' := (higherHolderCurvatureDegreeOneL C hα k n).isClosed_ker.completeSpace_coe
  have hLift (b : E) (hb : b ∈ U) : ∃ w : S', i w = V b :=
    exists_linkHigherHolderHeight_of_contDiff C hα n (V b) (fun a => hSmooth b hb a ((2 + n) + 1))
  choose Vsub hVsub using hLift
  let V' (b : E) : S' := if hb : b ∈ U then Vsub b hb else 0
  have hV' (b : E) (hb : b ∈ U) : i (V' b) = V b := by
    simp only [V', dite_eq_left hb, hVsub]
  refine ⟨V', ?_, hV'⟩
  intro b hb
  obtain ⟨M', hM', hCompat⟩ := hCurv n (V' b) (by rw [hV' b hb]; exact (hV b hb).2.1)
    (by rw [hV' b hb]; exact (hV b hb).2.2)
    (by rw [hV' b hb]; exact fun a => hSmooth b hb a (n + 3))
  let F : S → Y := fun w => Q (M w)
  let F' : S' → Y' := fun w => Q' (M' w)
  have hQ (w : T) : HasFDerivAt Q Q w :=
    @ContinuousLinearMap.hasFDerivAt ℝ _ T _ _ _ Y _ _ _ Q w
  have hF : HasFDerivAt F (Q.comp (fderiv ℝ M (V b))) (V b) :=
    (hQ (M (V b))).comp (V b) (hMA (V b) (hV b hb).1).differentiableAt.hasFDerivAt
  have hQ' (w : T') : AnalyticAt ℝ Q' w :=
    @ContinuousLinearMap.analyticAt ℝ _ T' _ _ Y' _ _ Q' w
  have hF' : AnalyticAt ℝ F' (V' b) := (hQ' (M' (V' b))).comp hM'
  have hD (w : π.ker) : (fderiv ℝ F (V b)) w.val =
      holderComplementaryCurvatureDerivativeAt C hsphere hα k M (V b) w := by
    rw [hF.fderiv]
    rfl
  have hFL : Function.Bijective ((fderiv ℝ F (V b)).comp π.ker.subtypeL) := by
    have he : ((fderiv ℝ F (V b)).comp π.ker.subtypeL) =
        holderComplementaryCurvatureDerivativeAt C hsphere hα k M (V b) := by
      apply ContinuousLinearMap.ext
      exact hD
    rw [he]
    exact (hIso b hb).bijective
  have hComm : ∀ᶠ w in 𝓝 (V' b), j (F' w) = F (i w) :=
    hCompat.mono fun w hw => by
      change higherHolderCurvatureComplementInclusionL C hα k n
          (higherHolderCurvatureComplementL C hsphere hα k n (M' w)) = Q (M (i w))
      rw [higherHolderCurvatureComplementL_comm, hw]
  have hUb : ∀ᶠ a in 𝓝 b, a ∈ U := hU.mem_nhds hb
  have hVnear : ∀ᶠ a in 𝓝 b, i (V' a) = V a := hUb.mono hV'
  have hParamNear : ∀ᶠ a in 𝓝 b, π (V a) = a := hUb.mono hParam
  exact @analyticAt_of_normalizedProjectedGraph_of_solution_regular E S S' Y Y'
    normE spaceE completeE normS spaceS normS' spaceS' completeS' normY spaceY normY' spaceY' completeY'
    π π' I I'
    (holderHeightDegreeOneL_inclusion C hsphere hα k) (higherHolderHeightDegreeOneL_inclusion C hsphere hα k n)
    i j (linkHigherHolderHeightInclusionL_injective C hα n) (higherHolderCurvatureComplementInclusionL_injective C hα k n)
    (fun _ => rfl) (linkHigherHolderHeightInclusionL_degreeOne C hsphere k hα n) F F' V V' b
    hVnear hParamNear (hUnique b hb) hComm
    (hSol b hb) hF.differentiableAt hF' hFL (fun w f h => hReg n b hb w f ((hD w).symm.trans h))

end

end Schauder.Analyticity
