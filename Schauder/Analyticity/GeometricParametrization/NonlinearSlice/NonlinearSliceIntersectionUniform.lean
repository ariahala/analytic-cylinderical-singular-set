import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnulusCore
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceFiniteCover

/-! # A common threshold for the local intersection solves on an annulus -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d n : ℕ} {Γ : Set (Vec d)}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- At the model radius, angle and spine point, set the translation and
degree-one parameters to zero. -/
def unitAnnulusSliceModelParameters (B : Type*) [Zero B] {l d n : ℕ}
    (x : ℝ × Vec l × Vec n) : UnitAnnulusSliceParameters B l d n :=
  (0, (0, x.2.1), x.1, x.2.2)

/-- The domain of a local intersection solve and its quantitative data,
all chosen before the horizontal perturbation. -/
structure UnitAnnulusSliceIntersectionPatch
    (A : LinkAtlas l Γ) (i : Fin A.count) (x : ℝ × Vec l × Vec n)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    (U : Set B) (G : Set (ℝ × Vec l × Vec n)) where
  normalDomain : Set (Vec l)
  parameterRadius : ℝ
  unknownRadius : ℝ
  perturbationBound : ℝ
  isOpen_normalDomain : IsOpen normalDomain
  normalDomain_subset : normalDomain ⊆ (A.param i).source
  parameterRadius_pos : 0 < parameterRadius
  unknownRadius_pos : 0 < unknownRadius
  perturbationBound_pos : 0 < perturbationBound
  parameter_mem : ∀ e ∈ ball (unitAnnulusSliceModelParameters B (d := d) x) parameterRadius,
    e.2.1 ∈ U ×ˢ normalDomain ∧ 0 < e.2.2.1
  horizontal_mem : ∀ e ∈ ball (unitAnnulusSliceModelParameters B (d := d) x) parameterRadius,
    ∀ z ∈ ball ((x.1, x.2.1, 0) : UnitAnnulusSliceUnknowns A i x.2.1) unknownRadius,
      0 < z.1 ∧ z.2.1 ∈ (A.param i).source ∧ (z.1, z.2.1, e.2.2.2) ∈ G
  normalCoordinates : ∀ p ∈ normalDomain,
    ∃ L : sphericalNormalFiber Γ (A.param i x.2.1) ≃ₗᵢ[ℝ] sphericalNormalFiber Γ (A.param i p),
      ∀ v, (L v).val = unitAnnulusBaseNormalCoordinates A i x.2.1 p v.val
  solve : ∀ u : ℝ × Vec l × Vec n → Vec d, ContDiffOn ℝ ∞ u G →
    (∀ w ∈ G, ‖u w‖ ≤ perturbationBound) →
    (∀ w ∈ G, ‖fderiv ℝ u w‖ ≤ perturbationBound) →
    let F := unitAnnulusIntersectionResidual A i x.2.1 Θ T u
    let V := ball (unitAnnulusSliceModelParameters B (d := d) x) parameterRadius
    let W := ball ((x.1, x.2.1, 0) : UnitAnnulusSliceUnknowns A i x.2.1) unknownRadius
    ∃ g : UnitAnnulusSliceParameters B l d n → UnitAnnulusSliceUnknowns A i x.2.1,
      ContDiffOn ℝ ∞ g V ∧ ∀ e ∈ V,
        g e ∈ W ∧ F (e, g e) = 0 ∧ ∀ z ∈ W, F (e, z) = 0 → z = g e

variable [CompleteSpace B]

private theorem nonempty_unitAnnulusSliceIntersectionPatch
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (x : ℝ × Vec l × Vec n)
    (hr : 0 < x.1) (hp : x.2.1 ∈ (A.param i).source)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ Θ (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ T (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, x.2.1) = (A.param i x.2.1).val) (hT₀ : T (0, x.2.1) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hx : x ∈ G) :
    Nonempty (UnitAnnulusSliceIntersectionPatch A i x Θ T U G) := by
  obtain ⟨V, s, R, ε, hV, hVS, hs, hR, hε, hparams, hhoriz, hnormal, hsolve⟩ :=
    exists_contDiff_unitAnnulusSliceIntersection A hsphere i x.2.1 hp x.1 hr x.2.2
      Θ T hU h0 hΘ hT hΘ₀ hT₀ hG hx
  exact ⟨⟨V, s, R, ε, hV, hVS, hs, hR, hε, hparams, hhoriz, hnormal, hsolve⟩⟩

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 65000 in
/-- Finitely many patches cover the compact annulus cores. One positive
threshold, fixed before the perturbations, controls both the horizontal
$C^1$ smallness allowed on each selected patch and the size of the
translation and link label at which those patches cover the cores. Each
selected patch retains its own ball of unique local solutions. -/
theorem exists_uniform_unitAnnulusSliceIntersection_on_compact_cover
    {A : LinkAtlas l Γ} (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (rMin rMax baseRadius : ℝ) (hrMin : 0 < rMin)
    (Θ : Fin C.count → B × Vec l → Vec d) (T : Fin C.count → B × Vec l → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ∀ j, ContDiffOn ℝ ∞ (Θ j) (U ×ˢ (A.param (C.index j)).source))
    (hT : ∀ j, ContDiffOn ℝ ∞ (T j) (U ×ˢ (A.param (C.index j)).source))
    (hModel : ∀ j p, p ∈ (A.param (C.index j)).source →
      Θ j (0, p) = (A.param (C.index j) p).val ∧ T j (0, p) = 1)
    (G : Fin C.count → Set (ℝ × Vec l × Vec n)) (hG : ∀ j, IsOpen (G j))
    (hCore : ∀ j, unitAnnulusClosedChartCore C j rMin rMax baseRadius ⊆ G j) :
    let K := fun j => unitAnnulusClosedChartCore (n := n) C j rMin rMax baseRadius
    ∃ (δ : ℝ) (P : ∀ j, Finset (K j))
      (patch : ∀ j (c : K j), c ∈ P j →
        UnitAnnulusSliceIntersectionPatch A (C.index j) c.val (Θ j) (T j) U (G j)),
      0 < δ ∧
      (∀ j c (hc : c ∈ P j), δ ≤ (patch j c hc).perturbationBound) ∧
      ∀ j x, x ∈ K j → ∃ (c : K j) (hc : c ∈ P j),
        ∀ (a : Vec d) (b : B), ‖a‖ < δ → ‖b‖ < δ →
          (a, (b, x.2.1), x.1, x.2.2) ∈
            ball (unitAnnulusSliceModelParameters B (d := d) c.val) (patch j c hc).parameterRadius := by
  classical
  let K := fun j => unitAnnulusClosedChartCore (n := n) C j rMin rMax baseRadius
  let PatchAt (j : Fin C.count) (c : K j) :=
    UnitAnnulusSliceIntersectionPatch A (C.index j) c.val (Θ j) (T j) U (G j)
  let mkPatch (j : Fin C.count) (c : K j) : PatchAt j c := Classical.choice (by
    obtain ⟨hr, hp⟩ := unitAnnulusClosedChartCore_pos_source C j hrMin c.property
    obtain ⟨hΘ₀, hT₀⟩ := hModel j c.val.2.1 hp
    exact nonempty_unitAnnulusSliceIntersectionPatch A hsphere (C.index j) c.val hr hp
      (Θ j) (T j) hU h0 (hΘ j) (hT j) hΘ₀ hT₀ (hG j) (hCore j c.property))
  let model : (ℝ × Vec l × Vec n) → UnitAnnulusSliceParameters B l d n :=
    unitAnnulusSliceModelParameters B
  have hmodel : Continuous model := by
    change Continuous (fun x : ℝ × Vec l × Vec n => ((0 : Vec d), ((0 : B), x.2.1), x.1, x.2.2))
    fun_prop
  let patchCover (j : Fin C.count) (c : K j) : Set (ℝ × Vec l × Vec n) :=
    model ⁻¹' ball (model c.val) ((mkPatch j c).parameterRadius / 2)
  let bound (j : Fin C.count) (c : K j) : ℝ :=
    min ((mkPatch j c).parameterRadius / 2) (mkPatch j c).perturbationBound
  have hCoverOpen (j : Fin C.count) (c : K j) : IsOpen (patchCover j c) :=
    isOpen_ball.preimage hmodel
  have hCoverSelf (j : Fin C.count) (c : K j) : c.val ∈ patchCover j c := by
    change model c.val ∈ ball (model c.val) ((mkPatch j c).parameterRadius / 2)
    exact mem_ball_self (half_pos (mkPatch j c).parameterRadius_pos)
  have hbound (j : Fin C.count) (c : K j) : 0 < bound j c :=
    lt_min (half_pos (mkPatch j c).parameterRadius_pos) (mkPatch j c).perturbationBound_pos
  obtain ⟨δ, hδ, P, hCover, hcommon⟩ :=
    exists_indexed_finset_subcover_with_le K
      (fun j => isCompact_unitAnnulusClosedChartCore C j rMin rMax baseRadius)
      patchCover hCoverOpen hCoverSelf bound hbound
  refine ⟨δ, P, fun j c _ => mkPatch j c, hδ, ?_, ?_⟩
  · intro j c hc
    exact (hcommon j c hc).trans (min_le_right _ _)
  · intro j x hx
    obtain ⟨c, hc, hNear⟩ := mem_iUnion₂.mp (hCover j hx)
    refine ⟨c, hc, ?_⟩
    intro a b ha hb
    let e : UnitAnnulusSliceParameters B l d n := (a, (b, x.2.1), x.1, x.2.2)
    have hDisplacement : dist e (model x) < δ := by
      change dist ((a, (b, x.2.1), x.1, x.2.2) : UnitAnnulusSliceParameters B l d n)
        (0, (0, x.2.1), x.1, x.2.2) < δ
      rw [unitAnnulusSliceParameters_dist_model]
      exact max_lt ha hb
    have hδRadius : δ ≤ (mkPatch j c).parameterRadius / 2 :=
      (hcommon j c hc).trans (min_le_left _ _)
    change dist (model x) (model c.val) < (mkPatch j c).parameterRadius / 2 at hNear
    change dist e (model c.val) < (mkPatch j c).parameterRadius
    calc
      dist e (model c.val) ≤ dist e (model x) + dist (model x) (model c.val) := dist_triangle _ _ _
      _ < (mkPatch j c).parameterRadius / 2 + (mkPatch j c).parameterRadius / 2 :=
        add_lt_add (hDisplacement.trans_le hδRadius) hNear
      _ = (mkPatch j c).parameterRadius := add_halves _

/-- The compact chart cores represent every physical annular point with
radius in the chosen interval and spine point in the chosen closed ball. -/
theorem exists_unitAnnulusClosedChartCore_preimage
    {A : LinkAtlas l Γ} (C : AnnularChartCover A) (θ : Γ)
    {rMin rMax baseRadius r : ℝ} {y : Vec n}
    (hr : r ∈ Icc rMin rMax) (hy : y ∈ closedBall 0 baseRadius) :
    ∃ (j : Fin C.count) (p : Vec l),
      (r, p, y) ∈ unitAnnulusClosedChartCore C j rMin rMax baseRadius ∧
        A.param (C.index j) p = θ := by
  obtain ⟨j, p, hp, hθ⟩ := C.covers θ
  exact ⟨j, p, ⟨hr, ball_subset_closedBall hp, hy⟩, hθ⟩

end Schauder.Analyticity
