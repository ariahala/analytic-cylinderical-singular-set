import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderLocalLift

/-! # Higher Hölder lifts of solutions of the moving linear chart equation -/

namespace Schauder.Analyticity

open Metric Set TauCeti.PDE TopologicalSpace
open scoped NNReal ContDiff

noncomputable section

set_option maxHeartbeats 900000 in
/-- A low Hölder height solving a uniformly elliptic scalar-principal system
on each chart core lifts to the higher height space whenever the coefficients
and the transformed datum have the corresponding local Hölder jets. -/
theorem exists_linkHigherHolderHeight_of_linear_chart_equations
    {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}
    (C : AnnularChartCover A) (hα : 0 < α) (hα₁ : α < 1) (n : ℕ)
    (u : linkNormalHolderHeightSpace C α)
    {a : Fin C.count → Fin l → Fin l → Vec l → ℝ}
    {b : Fin C.count → Vec l → (Vec l →L[ℝ] Vec d) →L[ℝ] Vec d}
    {c : Fin C.count → Vec l → Vec d →L[ℝ] Vec d}
    {F : Fin C.count → Vec l → Vec d}
    (ha : ∀ j r s, HasLocalHolderJet α n (ball (C.center j) (C.radius j)) (a j r s))
    (hb : ∀ j, HasLocalHolderJet α n (ball (C.center j) (C.radius j)) (b j))
    (hc : ∀ j, HasLocalHolderJet α n (ball (C.center j) (C.radius j)) (c j))
    (hF : ∀ j, HasLocalHolderJet α n (ball (C.center j) (C.radius j)) (F j))
    (hell : ∀ j, ∃ lam Λ, UniformlyEllipticOn (ball (C.center j) (C.radius j))
      (fun p => Matrix.of fun r s => a j r s p) lam Λ)
    (heq : ∀ j p, p ∈ ball (C.center j) (C.radius j) →
      let w (x : Vec l) := (holderHeightSection C u (A.param (C.index j) x)).val
      (∑ r, ∑ s, a j r s p • chartPartial r (chartPartial s w) p) +
        b j p (fderiv ℝ w p) + c j p (w p) = F j p) :
    ∃ U, linkHigherHolderHeightInclusionL C hα₁.le n U = u := by
  apply exists_linkHigherHolderHeight_of_hasLocalHolderJet C hα₁.le n u
  cases l with
  | zero =>
    intro i
    let w (x : Vec 0) := (holderHeightSection C u (A.param i x)).val
    exact HasLocalHolderJet.of_succ
      (contDiffOn_const.congr fun p _ => congrArg w (Subsingleton.elim p 0))
      (A.param i).open_source hα₁.le
  | succ l =>
    let Ω (j : Fin C.count) : Opens (Vec (l + 1)) := ⟨ball (C.center j) (C.radius j), isOpen_ball⟩
    have hsource (j : Fin C.count) : (Ω j : Set (Vec (l + 1))) ⊆ (A.param (C.index j)).source := by
      have hd : closedBall (C.center j) (C.radius j) ⊆ closedBall (C.center j) (2 * C.radius j) :=
        closedBall_subset_closedBall (by linarith only [(C.good j).1])
      exact ball_subset_closedBall.trans (hd.trans (C.good j).2)
    apply C.hasLocalHolderJet_of_open_cover Ω (fun _ => Subset.rfl) hsource hα hα₁.le
      (fun θ => (holderHeightSection C u θ).val)
    intro j
    let w (x : Vec (l + 1)) := (holderHeightSection C u (A.param (C.index j) x)).val
    have hW := HasLocalHolderJet.ofCkHolderSpaceOn (u.val j)
      (g := w) (fun p => holderHeightSection_apply _ _ _ p)
    have hdoubled : (Ω j : Set (Vec (l + 1))) ⊆ C.heightChartOpens j :=
      ball_subset_ball (by linarith only [(C.good j).1])
    have hw : HasLocalHolderJet α 2 (Ω j) w :=
      ⟨hW.1.mono hdoubled, fun K hK hcompact => hW.2 K (hK.trans hdoubled) hcompact⟩
    have heq' (p : Vec (l + 1)) (hp : p ∈ (Ω j : Set (Vec (l + 1)))) :
        (∑ r, ∑ s, a j r s p • chartPartial r (chartPartial s w) p) +
          b j p (fderiv ℝ w p) + c j p (w p) = F j p := heq j p hp
    obtain ⟨lam, Λ, hellj⟩ := hell j
    simpa only [Nat.add_comm n 2] using
      hasLocalHolderJet_of_elliptic_chart_equation_with_lower_order (U := Ω j) (a := a j)
        (Ω j).isOpen hα hα₁ hellj n (u := w) (F := F j) (b := b j) (c := c j)
        hw (ha j) (hb j) (hc j) (hF j) heq'

end

end Schauder.Analyticity
