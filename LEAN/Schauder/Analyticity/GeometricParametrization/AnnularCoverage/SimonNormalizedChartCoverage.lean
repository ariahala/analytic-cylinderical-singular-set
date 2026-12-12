import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceNormalizedChartInverse
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonPhysicalSliceEmbedding

/-! # Lifting a local horizontal chart inverse to the physical Simon slice -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {R η δ E : ℝ}
variable {σ τ ε C : ℝ} {bounds : ℕ → ℝ → ℝ} {Cs : ℕ → ℝ}
variable {χ : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- On a glued patch, reconstructing a point from the same solved gauge and
height agrees with the global physical parametrization. -/
theorem SimonPhysicalSlice.rescaledSolvedPoint_mem_range_parametrization
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs χ)
    (c : SimonAnnularCenter n τ)
    (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c.val E)
    (hHeight : EqOn P.height (physicalAnnularHeight c.val u.normal) (physicalAnnularBaseBall c.val))
    (hGauge : EqOn P.gauge (physicalAnnularGauge c.val (Φ c.val.2) u.gauge) (physicalAnnularBaseBall c.val))
    {e : Point n} (he : e ∈ ball ((1,0) : Point n) (1/8))
    (hp : spineRescale c.val.2 c.val.1 e ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ)
    (θ : Γ) :
    (Φ c.val.2,c.val.2) + c.val.1 • simonSlicePoint v u.normal u.gauge e θ ∈ range P.parametrization := by
  have hc : 0 < c.val.1 := c.property.1.1
  let p := spineRescale c.val.2 c.val.1 e
  have hBall : p ∈ physicalAnnularBaseBall c.val := by
    rw [← image_spineRescale_unitBaseBall hc]
    exact ⟨e,he,rfl⟩
  refine ⟨(⟨p,hp⟩,θ),?_⟩
  change simonSlicePoint v P.height P.gauge p θ = _
  rw [← simonSlicePoint_spineRescale v u.normal u.gauge (Φ c.val.2) hc.ne' e θ]
  simp only [simonSlicePoint, ← show p = spineRescale c.val.2 c.val.1 e from rfl, hHeight hBall, hGauge hBall]

set_option cleanup.letToHave false in
set_option maxHeartbeats 1000000 in
/-- A local inverse lifts every target in its smaller ball to the global
physical slice, when the decoded roots agree with the solved normal field. -/
theorem SimonPhysicalSlice.mem_range_parametrization_of_horizontal_chart_inverse_at_target
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs χ)
    (c : SimonAnnularCenter n τ)
    (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c.val E)
    (hHeight : EqOn P.height (physicalAnnularHeight c.val u.normal) (physicalAnnularBaseBall c.val))
    (hGauge : EqOn P.gauge (physicalAnnularGauge c.val (Φ c.val.2) u.gauge) (physicalAnnularBaseBall c.val))
    (hInside : ∀ e ∈ ball ((1,0) : Point n) (1/8),
      spineRescale c.val.2 c.val.1 e ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ)
    (i : Fin A.count) (p₀ : Vec l) (x₀ : ℝ × Vec l × Vec n)
    (z : (ℝ × Vec l × Vec n) → UnitAnnulusSliceUnknowns A i p₀)
    {r : ℝ} (hr : 0 < r)
    (hBase : ∀ x ∈ ball x₀ r, (x.1,x.2.2) ∈ ball ((1,0) : Point n) (1/8))
    (hz : ContDiffOn ℝ ∞ z (ball x₀ r))
    (hRoot : ∀ x ∈ ball x₀ r,
      UnitAnnulusPhysicalIsRoot (fun a => linkDirection (v a.1) a.2)
        (fun a => linkPolarNormalTransportAt (v a.1) a.2) u.horizontal
        (u.gauge (x.1,x.2.2)).1 (u.gauge (x.1,x.2.2)).2
        (x.1,A.param i x.2.1,x.2.2) (unitAnnulusDecodeIntersectionRoot A i p₀ x.2.1 (z x)))
    (hMatched : ∀ x ∈ ball x₀ r,
      (unitAnnulusDecodeIntersectionRoot A i p₀ x.2.1 (z x)).2.2 = u.normal (x.1,x.2.2) (A.param i x.2.1))
    (hCenter : dist (unitAnnulusNormalizedChartMap i p₀ z x₀) x₀ ≤ r/8)
    (hDerivative : ∀ x ∈ ball x₀ r,
      ‖fderiv ℝ (unitAnnulusNormalizedChartMap i p₀ z) x -
        ContinuousLinearMap.id ℝ (ℝ × Vec l × Vec n)‖ ≤ 1/2)
    (target : ℝ × Vec l × Vec n) (hTarget : target ∈ ball x₀ (r/8)) :
    (Φ c.val.2,c.val.2) + c.val.1 • unitAnnulusHorizontalGraph u.horizontal
      (target.1,A.param i target.2.1,target.2.2) ∈ range P.parametrization ∧
    ∃ e ∈ ball ((1,0) : Point n) (1/8), ∃ θ : Γ,
      unitAnnulusHorizontalGraph u.horizontal (target.1,A.param i target.2.1,target.2.2) =
        simonSlicePoint v u.normal u.gauge e θ := by
  obtain ⟨G,_,hInv⟩ := exists_unitAnnulusNormalizedChartInverse i p₀
    (fun a => linkDirection (v a.1) a.2) (fun a => linkPolarNormalTransportAt (v a.1) a.2)
    u.horizontal (fun x => u.gauge (x.1,x.2.2)) z x₀ hr hz hRoot hCenter hDerivative
  let x := G target
  obtain ⟨hx,_,_,hPoint⟩ := hInv target hTarget
  let e : Point n := (x.1,x.2.2)
  have hIn : e ∈ ball ((1,0) : Point n) (1/8) := hBase x hx
  have hGraph : unitAnnulusHorizontalGraph u.horizontal (target.1,A.param i target.2.1,target.2.2) =
      simonSlicePoint v u.normal u.gauge e (A.param i x.2.1) := by
    rw [hPoint, hMatched x hx]
    rfl
  refine ⟨?_,e,hIn,A.param i x.2.1,hGraph⟩
  rw [hGraph]
  exact P.rescaledSolvedPoint_mem_range_parametrization c u hHeight hGauge hIn (hInside e hIn) _

set_option cleanup.letToHave false in
set_option maxHeartbeats 1000000 in
/-- A local inverse of the horizontal radius–angle map, centred at the target
chart coordinates, places that horizontal witness point on the global slice.
The coordinate roots must realize the normal field of the chosen solved chart. -/
theorem SimonPhysicalSlice.mem_range_parametrization_of_horizontal_chart_inverse
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs χ)
    (c : SimonAnnularCenter n τ)
    (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c.val E)
    (hHeight : EqOn P.height (physicalAnnularHeight c.val u.normal) (physicalAnnularBaseBall c.val))
    (hGauge : EqOn P.gauge (physicalAnnularGauge c.val (Φ c.val.2) u.gauge) (physicalAnnularBaseBall c.val))
    (hInside : ∀ e ∈ ball ((1,0) : Point n) (1/8),
      spineRescale c.val.2 c.val.1 e ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ)
    (i : Fin A.count) (p₀ : Vec l) (x₀ : ℝ × Vec l × Vec n)
    (hCore : (x₀.1,x₀.2.2) ∈ ball ((1,0) : Point n) (1/16))
    (z : (ℝ × Vec l × Vec n) → UnitAnnulusSliceUnknowns A i p₀)
    {r : ℝ} (hr : 0 < r) (hrSmall : r ≤ 1/16)
    (hz : ContDiffOn ℝ ∞ z (ball x₀ r))
    (hRoot : ∀ x ∈ ball x₀ r,
      UnitAnnulusPhysicalIsRoot (fun a => linkDirection (v a.1) a.2)
        (fun a => linkPolarNormalTransportAt (v a.1) a.2) u.horizontal
        (u.gauge (x.1,x.2.2)).1 (u.gauge (x.1,x.2.2)).2
        (x.1,A.param i x.2.1,x.2.2) (unitAnnulusDecodeIntersectionRoot A i p₀ x.2.1 (z x)))
    (hMatched : ∀ x ∈ ball x₀ r,
      (unitAnnulusDecodeIntersectionRoot A i p₀ x.2.1 (z x)).2.2 = u.normal (x.1,x.2.2) (A.param i x.2.1))
    (hCenter : dist (unitAnnulusNormalizedChartMap i p₀ z x₀) x₀ ≤ r/8)
    (hDerivative : ∀ x ∈ ball x₀ r,
      ‖fderiv ℝ (unitAnnulusNormalizedChartMap i p₀ z) x -
        ContinuousLinearMap.id ℝ (ℝ × Vec l × Vec n)‖ ≤ 1/2) :
    (Φ c.val.2,c.val.2) + c.val.1 • unitAnnulusHorizontalGraph u.horizontal
      (x₀.1,A.param i x₀.2.1,x₀.2.2) ∈ range P.parametrization := by
  have hBase (x : ℝ × Vec l × Vec n) (hx : x ∈ ball x₀ r) :
      (x.1,x.2.2) ∈ ball ((1,0) : Point n) (1/8) := by
    have hProj : dist (x.1,x.2.2) (x₀.1,x₀.2.2) ≤ dist x x₀ := by
      simp only [Prod.dist_eq]
      exact max_le_max le_rfl (le_max_right _ _)
    apply mem_ball.mpr
    have h₁ := hProj.trans_lt (mem_ball.mp hx)
    have h₂ := mem_ball.mp hCore
    have ht := dist_triangle (x.1,x.2.2) (x₀.1,x₀.2.2) ((1,0) : Point n)
    linarith only [ht,h₁,h₂,hrSmall]
  exact (P.mem_range_parametrization_of_horizontal_chart_inverse_at_target c u hHeight hGauge
    hInside i p₀ x₀ z hr hBase hz hRoot hMatched hCenter hDerivative x₀
    (mem_ball_self (div_pos hr (by norm_num)))).1

end Schauder.Analyticity
