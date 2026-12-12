import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionUniqueness
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionOverlapExistence
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceOverlapCompact
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSlicePhysicalCore
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionUniform

/-! # Agreement of the local slice intersections on angular overlaps -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*}

/-- A root of the common horizontal intersection equation whose displacement
is in the normal fiber of the prescribed angle. -/
def UnitAnnulusPhysicalIsRoot
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (a : Vec d) (b : B)
    (x : UnitAnnulusPhysicalBase Γ n) (z : UnitAnnulusPhysicalRoot Γ) : Prop :=
  z.2.2 ∈ sphericalNormalFiber Γ x.2.1 ∧
    unitAnnulusPhysicalIntersectionResidual Θ T u a b x z = 0

/-- A chart solution represented in valid normal coordinates gives a root
of the common physical intersection equation. -/
theorem unitAnnulusPhysicalIsRoot_decode
    (A : LinkAtlas l Γ) (i : Fin A.count) {p₀ p : Vec l}
    (L : sphericalNormalFiber Γ (A.param i p₀) ≃ₗᵢ[ℝ] sphericalNormalFiber Γ (A.param i p))
    (hL : ∀ v, (L v).val = unitAnnulusBaseNormalCoordinates A i p₀ p v.val)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (a : Vec d) (b : B) (r : ℝ) (y : Vec n)
    (z : UnitAnnulusSliceUnknowns A i p₀)
    (hz : unitAnnulusIntersectionResidual A i p₀ (unitAnnulusAngularChartField A i Θ)
      (unitAnnulusAngularChartField A i T) (unitAnnulusHorizontalChartField A i u)
      ((a, (b, p), r, y), z) = 0) :
    UnitAnnulusPhysicalIsRoot Θ T u a b (r, A.param i p, y)
      (unitAnnulusDecodeIntersectionRoot A i p₀ p z) := by
  refine ⟨?_, (unitAnnulusIntersectionResidual_eq_physical A i p₀ p Θ T u a b r y z).symm.trans hz⟩
  change unitAnnulusBaseNormalCoordinates A i p₀ p z.2.2.val ∈ sphericalNormalFiber Γ (A.param i p)
  rw [← hL z.2.2]
  exact (L z.2.2).property

/-- Each reference point on the compact physical core has a representative in
one of the supplied horizontal chart domains. -/
theorem exists_chart_at_unitAnnulusClosedPhysicalCore
    (C : AnnularChartCover A) {rMin rMax baseRadius : ℝ} (hrMin : 0 < rMin)
    (G : Fin C.count → Set (ℝ × Vec l × Vec n))
    (hCore : ∀ j, unitAnnulusClosedChartCore C j rMin rMax baseRadius ⊆ G j)
    {x : UnitAnnulusPhysicalBase Γ n} (hx : x ∈ unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius) :
    ∃ (j : Fin C.count) (p : Vec l), 0 < x.1 ∧ p ∈ (A.param (C.index j)).source ∧
      A.param (C.index j) p = x.2.1 ∧ (x.1, p, x.2.2) ∈ G j := by
  obtain ⟨j, p, hp, hθ⟩ := exists_unitAnnulusClosedChartCore_preimage C x.2.1 hx.1 hx.2.2
  obtain ⟨hr, hsource⟩ := unitAnnulusClosedChartCore_pos_source C j hrMin hp
  exact ⟨j, p, hr, hsource, hθ, hCore j hp⟩

variable [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 70000 in
/-- There is a common physical uniqueness radius over the compact annulus
core. Two roots expressed in the same geometric variables agree, even if
they were obtained in different angular charts. -/
theorem exists_uniform_unitAnnulusPhysicalIntersectionUniqueness
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (rMin rMax baseRadius : ℝ) (hrMin : 0 < rMin)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ∀ j : Fin C.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A (C.index j) Θ)
        (U ×ˢ (A.param (C.index j)).source))
    (hT : ∀ j : Fin C.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A (C.index j) T)
        (U ×ˢ (A.param (C.index j)).source))
    (hModel : ∀ θ : Γ, Θ (0, θ) = θ.val ∧ T (0, θ) = 1)
    (G : Fin C.count → Set (ℝ × Vec l × Vec n)) (hG : ∀ j, IsOpen (G j))
    (hCore : ∀ j, unitAnnulusClosedChartCore C j rMin rMax baseRadius ⊆ G j) :
    let K := unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ x ∈ K,
      ∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
        (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u ε) →
        ∀ (a : Vec d) (b : B), ‖a‖ < ε → ‖b‖ < ε →
        ∀ z ∈ ball (unitAnnulusPhysicalModel x) η, ∀ z' ∈ ball (unitAnnulusPhysicalModel x) η,
          UnitAnnulusPhysicalIsRoot Θ T u a b x z →
          UnitAnnulusPhysicalIsRoot Θ T u a b x z' → z = z' := by
  let K := unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius
  let Good (ε : ℝ) (x : UnitAnnulusPhysicalBase Γ n) (z z' : UnitAnnulusPhysicalRoot Γ) : Prop :=
    ∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
      (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u ε) →
      ∀ (a : Vec d) (b : B), ‖a‖ < ε → ‖b‖ < ε →
        UnitAnnulusPhysicalIsRoot Θ T u a b x z →
        UnitAnnulusPhysicalIsRoot Θ T u a b x z' → z = z'
  have hmono {ε ε' : ℝ} {x : UnitAnnulusPhysicalBase Γ n} {z z' : UnitAnnulusPhysicalRoot Γ}
      (h : ε' ≤ ε) (hGood : Good ε x z z') : Good ε' x z z' := by
    intro u hu a b ha hb hz hz'
    exact hGood u (fun j => (hu j).mono h) a b (ha.trans_le h) (hb.trans_le h) hz hz'
  have hlocal (x₀ : UnitAnnulusPhysicalBase Γ n) (hx₀ : x₀ ∈ K) :
      ∃ (ε η : ℝ), 0 < ε ∧ 0 < η ∧ ∃ O : Set (UnitAnnulusPhysicalBase Γ n),
        IsOpen O ∧ x₀ ∈ O ∧ ∀ x ∈ O ∩ K,
          ∀ z ∈ ball (unitAnnulusPhysicalModel x) η, ∀ z' ∈ ball (unitAnnulusPhysicalModel x) η,
            Good ε x z z' := by
    obtain ⟨j, p, hr, hp, hθ, hxG⟩ := exists_chart_at_unitAnnulusClosedPhysicalCore C hrMin G hCore hx₀
    obtain ⟨ε, η, hε, hη, O, hO, hcenter, huniq⟩ :=
      exists_local_unitAnnulusPhysicalIntersectionUniqueness A hsphere (C.index j) p hp
        x₀.1 hr x₀.2.2 Θ T hU h0 (hΘ j) (hT j)
        (hModel (A.param (C.index j) p)).1 (hModel (A.param (C.index j) p)).2 (hG j) hxG
    have heq : (x₀.1, A.param (C.index j) p, x₀.2.2) = x₀ :=
      Prod.ext rfl (Prod.ext hθ rfl)
    refine ⟨ε, η, hε, hη, O, hO, heq ▸ hcenter, ?_⟩
    intro x hx z hz z' hz' u hu a b ha hb hroot hroot'
    exact huniq x hx.1 u (hu j) a b ha hb z hz z' hz' hroot.1 hroot'.1 hroot.2 hroot'.2
  obtain ⟨ε, η, hε, hη, huniq⟩ :=
    exists_uniform_radius_of_local_model_balls K
      (isCompact_unitAnnulusClosedPhysicalCore A n rMin rMax baseRadius)
      unitAnnulusPhysicalModel Good hmono hlocal
  refine ⟨ε, η, hε, hη, ?_⟩
  intro x hx u hu a b ha hb z hz z' hz' hroot hroot'
  exact huniq x hx z hz z' hz' u hu a b ha hb hroot hroot'

set_option maxHeartbeats 3400000 in
set_option synthInstance.maxHeartbeats 70000 in
/-- One physical intersection on the entire compact annulus core. The
positive smallness threshold and the physical uniqueness balls are fixed
before choosing the common horizontal graph. The local chart constructions
give a root in this common ball, and all chart solutions there agree. -/
theorem exists_uniform_unitAnnulusSliceIntersection_on_angular_overlaps
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (rMin rMax baseRadius : ℝ) (hrMin : 0 < rMin)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ∀ j : Fin C.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A (C.index j) Θ)
        (U ×ˢ (A.param (C.index j)).source))
    (hT : ∀ j : Fin C.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A (C.index j) T)
        (U ×ˢ (A.param (C.index j)).source))
    (hModel : ∀ θ : Γ, Θ (0, θ) = θ.val ∧ T (0, θ) = 1)
    (G : Fin C.count → Set (ℝ × Vec l × Vec n)) (hG : ∀ j, IsOpen (G j))
    (hCore : ∀ j, unitAnnulusClosedChartCore C j rMin rMax baseRadius ⊆ G j) :
    let K := unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ x ∈ K,
      ∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
        (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u ε) →
        ∀ (a : Vec d) (b : B), ‖a‖ < ε → ‖b‖ < ε →
          ∃! z : UnitAnnulusPhysicalRoot Γ,
            z ∈ ball (unitAnnulusPhysicalModel x) η ∧ UnitAnnulusPhysicalIsRoot Θ T u a b x z := by
  let K := unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius
  obtain ⟨εu, η, hεu, hη, hUniq⟩ :=
    exists_uniform_unitAnnulusPhysicalIntersectionUniqueness C hsphere rMin rMax baseRadius hrMin
      Θ T hU h0 hΘ hT hModel G hG hCore
  let Good (ε : ℝ) (x : UnitAnnulusPhysicalBase Γ n) : Prop :=
    ∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
      (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u ε) →
      ∀ (a : Vec d) (b : B), ‖a‖ < ε → ‖b‖ < ε →
        ∃ z ∈ ball (unitAnnulusPhysicalModel x) η, UnitAnnulusPhysicalIsRoot Θ T u a b x z
  have hmono {ε ε' : ℝ} {x : UnitAnnulusPhysicalBase Γ n}
      (h : ε' ≤ ε) (hGood : Good ε x) : Good ε' x := by
    intro u hu a b ha hb
    exact hGood u (fun j => (hu j).mono h) a b (ha.trans_le h) (hb.trans_le h)
  have hlocal (x₀ : UnitAnnulusPhysicalBase Γ n) (hx₀ : x₀ ∈ K) :
      ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set (UnitAnnulusPhysicalBase Γ n), IsOpen O ∧ x₀ ∈ O ∧
        ∀ x ∈ O ∩ K, Good ε x := by
    obtain ⟨j, p, hr, hp, hθ, hxG⟩ := exists_chart_at_unitAnnulusClosedPhysicalCore C hrMin G hCore hx₀
    obtain ⟨ε, hε, O, hO, hcenter, hex⟩ :=
      exists_local_unitAnnulusPhysicalIntersection A hsphere (C.index j) p hp
        x₀.1 hr x₀.2.2 Θ T hU h0 (hΘ j) (hT j)
        (hModel (A.param (C.index j) p)).1 (hModel (A.param (C.index j) p)).2 (hG j) hxG η hη
    have heq : (x₀.1, A.param (C.index j) p, x₀.2.2) = x₀ :=
      Prod.ext rfl (Prod.ext hθ rfl)
    refine ⟨ε, hε, O, hO, heq ▸ hcenter, ?_⟩
    intro x hx u hu a b ha hb
    exact hex x hx.1 u (hu j) a b ha hb
  obtain ⟨εe, hεe, hExist⟩ :=
    exists_uniform_threshold_of_local_open K
      (isCompact_unitAnnulusClosedPhysicalCore A n rMin rMax baseRadius) Good hmono hlocal
  refine ⟨min εu εe, η, lt_min hεu hεe, hη, ?_⟩
  intro x hx u hu a b ha hb
  have huE := fun j => (hu j).mono (min_le_right εu εe)
  have huU := fun j => (hu j).mono (min_le_left εu εe)
  obtain ⟨z, hz, hroot⟩ :=
    hExist x hx u huE a b (ha.trans_le (min_le_right _ _)) (hb.trans_le (min_le_right _ _))
  refine ⟨z, ⟨hz, hroot⟩, ?_⟩
  intro z' hz'
  exact hUniq x hx u huU a b (ha.trans_le (min_le_left _ _)) (hb.trans_le (min_le_left _ _))
    z' hz'.1 z hz hz'.2 hroot

omit [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] in
/-- The unique near-model roots give one reference normal section at a
fixed radius and spine point. The physical displacement of any chart
solution in the common uniqueness neighborhood is its value. -/
theorem exists_unitAnnulusIntersectionNormalSection
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (a : Vec d) (b : B)
    (r : ℝ) (y : Vec n) (η : ℝ)
    (hRoot : ∀ θ : Γ, ∃! z : UnitAnnulusPhysicalRoot Γ,
      z ∈ ball (unitAnnulusPhysicalModel (r, θ, y)) η ∧
        UnitAnnulusPhysicalIsRoot Θ T u a b (r, θ, y) z) :
    ∃ ξ : NormalSection Γ, ∀ θ : Γ,
      (∃ (t : ℝ) (angle : Γ),
        (t, angle, (ξ θ).val) ∈ ball (unitAnnulusPhysicalModel (r, θ, y)) η ∧
          UnitAnnulusPhysicalIsRoot Θ T u a b (r, θ, y) (t, angle, (ξ θ).val)) ∧
      ∀ z ∈ ball (unitAnnulusPhysicalModel (r, θ, y)) η,
        UnitAnnulusPhysicalIsRoot Θ T u a b (r, θ, y) z → z.2.2 = (ξ θ).val := by
  classical
  choose z hz hUniq using hRoot
  let ξ (θ : Γ) : sphericalNormalFiber Γ θ := ⟨(z θ).2.2, (hz θ).2.1⟩
  refine ⟨ξ, fun θ => ⟨⟨(z θ).1, (z θ).2.1, hz θ⟩, ?_⟩⟩
  intro w hw hroot
  exact congrArg (fun q : UnitAnnulusPhysicalRoot Γ => q.2.2) (hUniq θ w ⟨hw, hroot⟩)

end Schauder.Analyticity
