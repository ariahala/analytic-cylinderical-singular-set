import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderLocalLift
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyNearbyComplementaryIsomorphism

/-! # Higher Hölder regularity of the forcing recovered from a complementary solve -/

namespace Schauder.Analyticity

open Metric Set
open scoped NNReal ContDiff

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- The full curvature derivative in a complementary solve is the datum
plus the smooth lift of the degree-one component of the derivative. -/
theorem fderiv_eq_add_degreeOne_of_holderComplementaryCurvatureDerivativeAt
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (k : ℕ)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    (W : linkNormalHolderHeightSpace C α) (U : (holderHeightDegreeOneL C hα k).ker)
    {Z : linkNormalHolderCurvatureSpace C α}
    (hsolve : (holderComplementaryCurvatureDerivativeAt C hsphere hα k M W U).val = Z) :
    fderiv ℝ M W U.val = Z + holderHeightToCurvatureL C hα
      (linkDegreeOneHolderInclusion C hsphere k hα (holderCurvatureDegreeOneL C α k
        (fderiv ℝ M W U.val))) := by
  change (holderCurvatureComplementL C hsphere hα k (fderiv ℝ M W U.val)).val = Z at hsolve
  rw [holderCurvatureComplementL_apply] at hsolve
  exact sub_eq_iff_eq_add.mp hsolve

set_option maxHeartbeats 850000 in
/-- A compatible higher Hölder datum for the complementary equation makes
its full curvature derivative locally higher Hölder on the open chart cores. -/
theorem hasLocalHolderJet_fderiv_of_holderComplementaryCurvatureDerivativeAt
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (k n : ℕ)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    (W : linkNormalHolderHeightSpace C α) (U : (holderHeightDegreeOneL C hα k).ker)
    (F : linkNormalChartHolderSpace C n α)
    (hsolve : (holderComplementaryCurvatureDerivativeAt C hsphere hα k M W U).val =
      linkNormalChartHolderToCurvatureL C hα n F) (j : Fin C.count) :
    HasLocalHolderJet α n (ball (C.center j) (C.radius j))
      (fun p => holderCurvatureEvalL C α (A.param (C.index j) p) (fderiv ℝ M W U.val)) := by
  let Z := fderiv ℝ M W U.val
  let b := holderCurvatureDegreeOneL C α k Z
  let L := linkDegreeOneHolderInclusion C hsphere k hα b
  have hfull : Z = linkNormalChartHolderToCurvatureL C hα n F + holderHeightToCurvatureL C hα L :=
    fderiv_eq_add_degreeOne_of_holderComplementaryCurvatureDerivativeAt C hsphere hα k M W U hsolve
  obtain ⟨v, _, _, hv⟩ := linkDegreeOneHolderInclusion_exists_smooth C hsphere k hα b
  let w (p : Vec l) := (v.val (A.param (C.index j) p)).val
  let G := (F.val j).extend
  have hF : HasLocalHolderJet α n (C.heightChartOpens j) G :=
    HasLocalHolderJet.ofCkHolderSpaceOn (F.val j) (F.val j).extend_apply
  have hcore : ball (C.center j) (C.radius j) ⊆ C.heightChartOpens j :=
    ball_subset_ball (by linarith only [(C.good j).1])
  have hsource : ball (C.center j) (C.radius j) ⊆ (A.param (C.index j)).source :=
    hcore.trans (ball_subset_closedBall.trans (C.good j).2)
  have hG : HasLocalHolderJet α n (ball (C.center j) (C.radius j)) G :=
    ⟨hF.1.mono hcore, fun K hK hcompact => hF.2 K (hK.trans hcore) hcompact⟩
  have hw : HasLocalHolderJet α n (ball (C.center j) (C.radius j)) w :=
    HasLocalHolderJet.of_succ ((v.property (C.index j) (n + 1)).mono hsource) isOpen_ball hα
  refine (hG.add hw isOpen_ball).congr isOpen_ball ?_
  intro p hp
  let q : C.curvatureChartCore j := ⟨p, ball_subset_closedBall hp⟩
  change G p + w p = holderCurvatureEvalL C α (A.param (C.index j) q) Z
  rw [hfull, map_add, holderCurvatureEvalL_chart, holderCurvatureEvalL_chart,
    linkNormalChartHolderToCurvatureL_apply, holderHeightToCurvatureL_apply]
  change G (C.coreToHeight j q) + w p = F.val j (C.coreToHeight j q) + L.val j (C.coreToHeight j q)
  refine congrArg₂ (· + ·) ((F.val j).extend_apply (C.coreToHeight j q)) ?_
  exact (smoothLinkHolderHeight_apply C hα v j (C.coreToHeight j q)).symm.trans
    (congrArg (fun V : linkNormalHolderHeightSpace C α => V.val j (C.coreToHeight j q)) hv)

end

end Schauder.Analyticity
