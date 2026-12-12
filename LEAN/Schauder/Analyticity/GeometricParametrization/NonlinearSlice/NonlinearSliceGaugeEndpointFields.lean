import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionCover

/-! # Physical endpoint normal fields in trial and base variables -/

namespace Schauder.Analyticity

open Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology

/-- Translation, link label, prescribed radius and spine point, with the angle held fixed. -/
abbrev UnitAnnulusGaugeParameters (B : Type*) (d n : ℕ) := Vec d × B × ℝ × Vec n

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Interior of the covered annulus and of the common trial-parameter balls. -/
noncomputable def unitAnnulusGaugeInterior (δ : ℝ) : Set (UnitAnnulusGaugeParameters B d n) :=
  ball 0 δ ×ˢ (ball 0 δ ×ˢ (Ioo (1/2) 2 ×ˢ ball 0 1))

omit [NormedSpace ℝ B] in
theorem isOpen_unitAnnulusGaugeInterior (δ : ℝ) :
    IsOpen (unitAnnulusGaugeInterior (B := B) (d := d) (n := n) δ) :=
  isOpen_ball.prod (isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball))

theorem convex_unitAnnulusGaugeInterior (δ : ℝ) :
    Convex ℝ (unitAnnulusGaugeInterior (B := B) (d := d) (n := n) δ) :=
  (convex_ball _ _).prod ((convex_ball _ _).prod ((convex_Ioo _ _).prod (convex_ball _ _)))

/-- The physical normal component of a selected root. -/
def unitAnnulusRootNormalAt
    (z : ℝ → Vec d → B → UnitAnnulusPhysicalBase Γ n → UnitAnnulusPhysicalRoot Γ)
    (t : ℝ) (x : UnitAnnulusGaugeParameters B d n) (θ : Γ) : Vec d :=
  (z t x.1 x.2.1 (x.2.2.1,θ,x.2.2.2)).2.2

/-- Physical root values and the jets in the trial parameters, radius, and spine.
The common comparison field is defined on the physical link itself. -/
structure UnitAnnulusGaugeEndpointFields
    {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H)
    (h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d) (a : ℝ) where
  root : ℝ → Vec d → B → UnitAnnulusPhysicalBase Γ n → UnitAnnulusPhysicalRoot Γ
  isRoot : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1,
    ∀ u b, ‖u‖ < D.threshold → ‖b‖ < D.threshold →
    root t u b x ∈ ball (unitAnnulusPhysicalModel x) D.tolerance ∧
      UnitAnnulusPhysicalIsRoot Θ T (fun w => (1-t) • h₀ w + t • h₁ w) u b x (root t u b x)
  value_sub_le : ∀ (x : UnitAnnulusGaugeParameters B d n) (θ : Γ),
    x.2.2.1 ∈ Icc (1/2) 2 → x.2.2.2 ∈ closedBall 0 1 →
    ‖x.1‖ < D.threshold → ‖x.2.1‖ < D.threshold →
    ‖unitAnnulusRootNormalAt root 1 x θ - unitAnnulusRootNormalAt root 0 x θ‖ ≤ D.bound 0 * a
  continuousAngle : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x : UnitAnnulusGaugeParameters B d n,
    x.2.2.1 ∈ Icc (1/2) 2 → x.2.2.2 ∈ closedBall 0 1 →
    ‖x.1‖ < D.threshold → ‖x.2.1‖ < D.threshold →
    Continuous (unitAnnulusRootNormalAt root t x)
  smooth : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x ∈ unitAnnulusGaugeInterior D.threshold, ∀ θ : Γ,
    ContDiffAt ℝ ∞ (fun p => unitAnnulusRootNormalAt root t p θ) x
  continuousJets : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ j : ℕ,
    ContinuousOn (fun w : UnitAnnulusGaugeParameters B d n × Γ =>
      iteratedFDeriv ℝ j (fun p => unitAnnulusRootNormalAt root t p w.2) w.1)
      (unitAnnulusGaugeInterior D.threshold ×ˢ univ)
  smooth_sub : ∀ x ∈ unitAnnulusGaugeInterior D.threshold, ∀ θ : Γ,
    ContDiffAt ℝ ∞ (fun p => unitAnnulusRootNormalAt root 1 p θ - unitAnnulusRootNormalAt root 0 p θ) x
  continuousJets_sub : ∀ j : ℕ, ContinuousOn (fun w : UnitAnnulusGaugeParameters B d n × Γ =>
      iteratedFDeriv ℝ j (fun p => unitAnnulusRootNormalAt root 1 p w.2 -
        unitAnnulusRootNormalAt root 0 p w.2) w.1) (unitAnnulusGaugeInterior D.threshold ×ˢ univ)
  jet_sub_le : ∀ j x, x ∈ unitAnnulusGaugeInterior D.threshold → ∀ θ : Γ,
    ‖iteratedFDeriv ℝ j (fun p => unitAnnulusRootNormalAt root 1 p θ -
      unitAnnulusRootNormalAt root 0 p θ) x‖ ≤ D.bound j * a

set_option maxHeartbeats 650000 in
/-- At each fixed physical angle the signed normal displacement obeys the same
trial/base Hölder estimate on the full open interior, with one constant for all angles. -/
theorem UnitAnnulusGaugeEndpointFields.holder_sub
    {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    {D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H}
    {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a : ℝ}
    (F : UnitAnnulusGaugeEndpointFields D h₀ h₁ a) (ha : 0 ≤ a) (θ : Γ)
    (m : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    HorizontalHolderBound (unitAnnulusGaugeInterior D.threshold)
      (fun x => unitAnnulusRootNormalAt F.root 1 x θ - unitAnnulusRootNormalAt F.root 0 x θ)
      m γ ((2 * ∑ k ∈ Finset.range (m+2), D.bound k) * a) := by
  rw [mul_assoc]
  apply horizontalHolderBound_of_succ (convex_unitAnnulusGaugeInterior (B := B) (d := d) (n := n) D.threshold)
    (fun x hx => F.smooth_sub x hx θ) (mul_nonneg (Finset.sum_nonneg (fun _ _ => D.bound_nonneg _)) ha) hγ hγ'
  intro k hk x hx
  exact (F.jet_sub_le k x hx θ).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => D.bound_nonneg j) (Finset.mem_range.mpr (by omega))) ha)

end Schauder.Analyticity
