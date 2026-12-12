import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightCovectorSlots
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightJetPath

/-! # Exact Sobolev covector formulas for the physical height coefficients -/

namespace Schauder.Analyticity

open ContinuousLinearMap Metric Module Set
open scoped BesselPotentialSpace

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

set_option quotPrecheck false in
local notation "ℐ" => SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 4200000 in
/-- The normalized physical height source coefficient is the sum of the
evaluated divided-height and angular Sobolev covector slots. Each normalized
physical base flux coefficient is the evaluated base-height-gradient slot. -/
theorem shapeCoefficient_normalHeight_eq_sobolevSlots
    {s : ℝ} (hs : finrank ℝ (Vec l) < 2 * s) (h₀ : 0 ≤ s)
    (F : ℐ → H^{s}(Vec l)) (hk : k = l + 1) (i : Fin A.count) (u : SmoothNormalSection A)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (p : SimonAnnularCenter n τ) (hb : (P.gauge p.val).2 ∈ U)
    (x : Vec l) (hx : x ∈ (A.param i).source)
    (hi : Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i) ((simonEuclideanChartCoords n hk).symm (p.val,x))))
    (hd : DifferentiableAt ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
      (P.realizedCovariantAreaFirstJet i p.val x))
    (hEval : ∀ w : ℐ,
      (chartBesselPointEvalL hs h₀ x (fderiv ℝ F (P.realizedCovariantAreaFirstJet i p.val x) w)).re =
        fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
          (P.realizedCovariantAreaFirstJet i p.val x) w) :
    let η := fun y => (u.val (A.param i y)).val
    let N := (sphericalNormalFiber Γ (A.param i x)).starProjection
    let Q := fderiv ℝ F (P.realizedCovariantAreaFirstJet i p.val x)
    let e := chartBesselPointEvalL hs h₀ x
    let J := p.val.1^l * Real.sqrt (linkChartMetric (A.param i) x).det
    (p.val.1 * P.shapeCoefficient hk (P.normalHeightShape u) i 0 (p.val,x)) / J =
      (e (simonAreaCovectorSlotL (X := ℐ) simonAreaDividedHeightSlot Q (η x))).re +
      (e (simonAreaCovectorSlotL (X := ℐ) simonAreaAngularGradientSlot Q (N.comp (fderiv ℝ η x)))).re ∧
    ∀ j : Fin (n+1), P.shapeCoefficient hk (P.normalHeightShape u) i j.succ (p.val,x) / J =
      (e (simonAreaCovectorSlotL (X := ℐ) simonAreaBaseHeightGradientSlot Q
        ((simonBaseCoordinate n j).smulRight (η x)))).re := by
  intro η N Q e J
  obtain ⟨hvalue,hflux⟩ :=
    P.hasDerivAt_normalHeightJetDensityPath_sobolevSlots hs h₀ F hk i u p x hx hd hEval
  have hphysical := P.hasDerivAt_normalHeightJetDensityPath hk i u hU hmodel
    (p := p.val) p.property (x := x) hx hb hi
  exact ⟨(hphysical 0).unique hvalue, fun j => (hphysical j.succ).unique (hflux j)⟩

end SimonPhysicalSlice

end

end Schauder.Analyticity
