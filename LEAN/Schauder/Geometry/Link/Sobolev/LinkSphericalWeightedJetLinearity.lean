import Schauder.Geometry.Link.Sobolev.LinkSobolev
import Schauder.Geometry.Link.Jets.LinkChartJetSuccessorLinearity
import Schauder.Geometry.Link.Jets.LinkChartJetSmooth

namespace Schauder

open MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

/-- Taking a weighted covariant jet component commutes with linear combinations of smooth sections. -/
theorem weightedJetComponent_linear_combination {l d s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u v w : SmoothNormalSection A) (a b : ℝ)
    (hw : ∀ θ : Γ, w.val θ = a • u.val θ + b • v.val θ)
    (t : LinkJetIndex A s) (p : Vec l) :
    weightedJetComponent A w t p =
      a • weightedJetComponent A u t p + b • weightedJetComponent A v t p := by
  by_cases hp : p ∈ A.integrationCell t.2.1
  · let i := t.2.1
    let U : Set (Vec l) := (A.param i).source
    have hU : IsOpen U := (A.param i).open_source
    have hpU : p ∈ U := hp.1
    have hdiff (z : SmoothNormalSection A) (j : ℕ) (J : Fin j → Fin l) :
        DifferentiableOn ℝ (fun q => linkChartJet (A.param i) z.val j q J) U :=
      (A.contDiffOn_linkChartJet hsphere z i j J 1).differentiableOn one_ne_zero
    have hjet (j : ℕ) :
        ∀ q ∈ U, ∀ J : Fin j → Fin l,
          linkChartJet (A.param i) w.val j q J =
            a • linkChartJet (A.param i) u.val j q J +
              b • linkChartJet (A.param i) v.val j q J := by
      induction j with
      | zero =>
          intro q _ J
          simpa only [linkChartJet, Submodule.coe_add, Submodule.coe_smul] using
            congrArg
              (fun z : sphericalNormalFiber Γ (A.param i q) => (z : Vec d))
              (hw (A.param i q))
      | succ j ih =>
          exact linkChartJet_succ_linear_combination (A.param i) u.val v.val w.val
            a b hU (hdiff u j) (hdiff v j) ih
    have hsmul (r : ℝ) (y z : Vec d) :
        r • (a • y + b • z) = a • (r • y) + b • (r • z) := by
      rw [smul_add, smul_comm r a, smul_comm r b]
    have hframe :
        linkFrameJet (A.param i) w.val t.1.val t.2.2 p =
          a • linkFrameJet (A.param i) u.val t.1.val t.2.2 p +
            b • linkFrameJet (A.param i) v.val t.1.val t.2.2 p := by
      simp only [linkFrameJet, hjet t.1.val p hpU, hsmul,
        Finset.sum_add_distrib, Finset.smul_sum]
    simp only [weightedJetComponent, Set.indicator_of_mem hp]
    rw [hframe, hsmul]
  · simp only [weightedJetComponent, Set.indicator_of_notMem hp, smul_zero, add_zero]

end

end Schauder
