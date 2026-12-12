import Schauder.Geometry.Link.Charts.LinkChartChristoffelSmooth
import Schauder.Geometry.Link.Charts.LinkTangentFiber

namespace Schauder

/-- In a unit-sphere link chart, each covariant jet of a smooth normal section
has smooth ambient components. -/
theorem LinkAtlas.contDiffOn_linkChartJet {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (i : Fin A.count)
    (j : ℕ) (I : Fin j → Fin l) (a : ℕ) :
    ContDiffOn ℝ a (fun p => linkChartJet (A.param i) u.val j p I)
      (A.param i).source := by
  induction j generalizing a with
  | zero =>
    exact u.property i a
  | succ j ih =>
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    let x := A.param i
    let J : Fin j → Fin l := fun b => I b.succ
    let W (K : Fin j → Fin l) (q : Vec l) := linkChartJet x u.val j q K
    let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
    have hnear := x.open_source.mem_nhds hp
    have hw (K : Fin j → Fin l) (m : ℕ) : ContDiffAt ℝ m (W K) p :=
      (ih K m).contDiffAt hnear
    have hD : ContDiffAt ℝ a (fderiv ℝ (W J)) p :=
      (hw J (a + 1)).fderiv_right (by exact_mod_cast le_rfl)
    have hpartial : ContDiffAt ℝ a (chartPartial (I 0) (W J)) p :=
      hD.clm_apply contDiffAt_const
    have hP : ContDiffAt ℝ a P p :=
      A.contDiffAt_sphericalNormalProjection hsphere hp a
    change ContDiffAt ℝ a (fun q => P q (chartPartial (I 0) (W J) q) -
      ∑ b : Fin j, ∑ c : Fin l,
        linkChristoffel x q (I 0) (J b) c • W (Function.update J b c) q) p
    apply (hP.clm_apply hpartial).sub
    apply ContDiffAt.sum
    intro b _
    apply ContDiffAt.sum
    intro c _
    exact ((A.contDiffOn_linkChristoffel i (I 0) (J b) c a).contDiffAt hnear).smul
      (hw (Function.update J b c) a)

end Schauder
