import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnulusCore
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersection

/-! The chart and physical versions of the horizontal slice equation. -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)}
variable {B : Type*} [NormedAddCommGroup B]

/-- The prescribed radius, reference angle, and spine point. -/
abbrev UnitAnnulusPhysicalBase (Γ : Set (Vec d)) (n : ℕ) := ℝ × Γ × Vec n

/-- The radius and angle of the horizontal point and the physical
displacement in the reference normal fiber. -/
abbrev UnitAnnulusPhysicalRoot (Γ : Set (Vec d)) := ℝ × Γ × Vec d

/-- The intersection variables on the model cone. -/
def unitAnnulusPhysicalModel (x : UnitAnnulusPhysicalBase Γ n) :
    UnitAnnulusPhysicalRoot Γ := (x.1, x.2.1, 0)

theorem continuous_unitAnnulusPhysicalModel :
    Continuous (unitAnnulusPhysicalModel : UnitAnnulusPhysicalBase Γ n → UnitAnnulusPhysicalRoot Γ) := by
  unfold unitAnnulusPhysicalModel
  fun_prop

/-- The horizontal perturbation in the chart of the horizontal angle. -/
def unitAnnulusHorizontalChartField (A : LinkAtlas l Γ) (i : Fin A.count)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (x : ℝ × Vec l × Vec n) : Vec d :=
  u (x.1, A.param i x.2.1, x.2.2)

/-- A family with a link parameter expressed in one angular chart. -/
def unitAnnulusAngularChartField {Y : Type*}
    (A : LinkAtlas l Γ) (i : Fin A.count) (f : B × Γ → Y) (x : B × Vec l) : Y :=
  f (x.1, A.param i x.2)

/-- The chart-wise smallness hypotheses for the local intersection solve. -/
def UnitAnnulusHorizontalChartSmall (A : LinkAtlas l Γ) (i : Fin A.count)
    (G : Set (ℝ × Vec l × Vec n)) (u : UnitAnnulusPhysicalBase Γ n → Vec d) (ε : ℝ) : Prop :=
  let v := unitAnnulusHorizontalChartField A i u
  ContDiffOn ℝ ∞ v G ∧ (∀ x ∈ G, ‖v x‖ ≤ ε) ∧ (∀ x ∈ G, ‖fderiv ℝ v x‖ ≤ ε)

theorem UnitAnnulusHorizontalChartSmall.mono {A : LinkAtlas l Γ} {i : Fin A.count}
    {G : Set (ℝ × Vec l × Vec n)} {u : UnitAnnulusPhysicalBase Γ n → Vec d} {ε δ : ℝ}
    (hu : UnitAnnulusHorizontalChartSmall A i G u ε) (hεδ : ε ≤ δ) :
    UnitAnnulusHorizontalChartSmall A i G u δ :=
  ⟨hu.1, fun x hx => (hu.2.1 x hx).trans hεδ, fun x hx => (hu.2.2 x hx).trans hεδ⟩

/-- The intersection residual on the physical link, with the normal
displacement expressed in the original normal fiber. -/
noncomputable def unitAnnulusPhysicalIntersectionResidual
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (a : Vec d) (b : B)
    (x : UnitAnnulusPhysicalBase Γ n) (z : UnitAnnulusPhysicalRoot Γ) : Vec d :=
  z.1 • z.2.1.val + u (z.1, z.2.1, x.2.2) -
    (a + x.1 • Θ (b, x.2.1) + T (b, x.2.1) z.2.2)

omit [NormedAddCommGroup B] in
theorem unitAnnulusIntersectionResidual_eq_physical
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ p : Vec l)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (a : Vec d) (b : B) (r : ℝ) (y : Vec n)
    (z : UnitAnnulusSliceUnknowns A i p₀) :
    unitAnnulusIntersectionResidual A i p₀ (unitAnnulusAngularChartField A i Θ)
      (unitAnnulusAngularChartField A i T) (unitAnnulusHorizontalChartField A i u)
      ((a, (b, p), r, y), z) =
    unitAnnulusPhysicalIntersectionResidual Θ T u a b (r, A.param i p, y)
      (z.1, A.param i z.2.1, unitAnnulusBaseNormalCoordinates A i p₀ p z.2.2.val) :=
  rfl

/-- The model slice parameter in a chosen chart, using the physical
point as the input. -/
noncomputable def unitAnnulusChartModelParameters
    (B : Type*) [Zero B] (A : LinkAtlas l Γ) (i : Fin A.count)
    (x : UnitAnnulusPhysicalBase Γ n) : UnitAnnulusSliceParameters B l d n :=
  (0, (0, (A.param i).symm x.2.1), x.1, x.2.2)

theorem eventually_unitAnnulusChartModelParameters_mem_ball
    (A : LinkAtlas l Γ) (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source)
    (r : ℝ) (y : Vec n) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x in 𝓝 ((r, A.param i p, y) : UnitAnnulusPhysicalBase Γ n),
      x.2.1 ∈ (A.param i).target ∧
      unitAnnulusChartModelParameters B A i x ∈
        ball ((0, (0, p), r, y) : UnitAnnulusSliceParameters B l d n) s := by
  let x₀ : UnitAnnulusPhysicalBase Γ n := (r, A.param i p, y)
  let e := A.param i
  have hp' : e p ∈ e.target := e.map_source hp
  have hsymm : ContinuousAt (fun x : UnitAnnulusPhysicalBase Γ n => e.symm x.2.1) x₀ :=
    (e.continuousAt_symm hp').comp_of_eq continuousAt_snd.fst rfl
  have hcont : ContinuousAt (unitAnnulusChartModelParameters B A i) x₀ := by
    change ContinuousAt (fun x : UnitAnnulusPhysicalBase Γ n =>
      ((0 : Vec d), ((0 : B), e.symm x.2.1), x.1, x.2.2)) x₀
    exact continuousAt_const.prodMk
      ((continuousAt_const.prodMk hsymm).prodMk (continuousAt_fst.prodMk continuousAt_snd.snd))
  have hEq : unitAnnulusChartModelParameters B A i x₀ =
      ((0, (0, p), r, y) : UnitAnnulusSliceParameters B l d n) := by
    change ((0, (0, (A.param i).symm (A.param i p)), r, y) : UnitAnnulusSliceParameters B l d n) =
      (0, (0, p), r, y)
    rw [(A.param i).left_inv hp]
  have h1 : ∀ᶠ x in 𝓝 x₀, x.2.1 ∈ e.target :=
    (continuousAt_snd.fst : ContinuousAt (fun x : UnitAnnulusPhysicalBase Γ n => x.2.1) x₀).eventually_mem
      (e.open_target.mem_nhds hp')
  have hN : ball ((0, (0, p), r, y) : UnitAnnulusSliceParameters B l d n) s ∈
      𝓝 (unitAnnulusChartModelParameters B A i x₀) := by
    rw [hEq]
    exact ball_mem_nhds _ hs
  exact h1.and (hcont.eventually_mem hN)

theorem unitAnnulusSliceParameters_mem_ball_of_model_mem_half
    (e₀ : UnitAnnulusSliceParameters B l d n) (p : Vec l) (r : ℝ) (y : Vec n)
    (a : Vec d) (b : B) {s ε : ℝ} (hε : ε ≤ s / 2)
    (ha : ‖a‖ < ε) (hb : ‖b‖ < ε)
    (hModel : ((0, (0, p), r, y) : UnitAnnulusSliceParameters B l d n) ∈ ball e₀ (s / 2)) :
    ((a, (b, p), r, y) : UnitAnnulusSliceParameters B l d n) ∈ ball e₀ s := by
  let x : UnitAnnulusSliceParameters B l d n := (a, (b, p), r, y)
  let m : UnitAnnulusSliceParameters B l d n := (0, (0, p), r, y)
  have hxm : dist x m < ε := (unitAnnulusSliceParameters_dist_model a b p r y).trans_lt (max_lt ha hb)
  change dist x e₀ < s
  calc
    dist x e₀ ≤ dist x m + dist m e₀ := dist_triangle _ _ _
    _ < s / 2 + s / 2 := add_lt_add (hxm.trans_le hε) (mem_ball.mp hModel)
    _ = s := add_halves _

end Schauder.Analyticity
