import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartMovingDirection
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonChartSobolevCovectorRealization
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalHeightCovectorCoefficients

/-! # The physical angular height flux in chart coordinates

In the manuscript, lines 2752–2770 take independent area partials and
form the normal-connection adjoint. Lines 2782–2794 identify the equation
by testing with high height variations. In chart coordinates the angular
derivative of the test is projected to the reference normal bundle, and the
weak pairing uses the link volume density. The derivative of the normal
projection acting on the value of the test is already included in the
divided-height partial of the covariant area density.
-/

namespace Schauder.Analyticity

open ContinuousLinearMap Metric Set
open scoped BesselPotentialSpace

open private hasDerivAt_density_slotRay from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightCovectorSlots

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fixed angular jet column with chart index `a` and ambient index `c`. -/
def simonAngularFluxDirection (a : Fin l) (c : Fin d) : SimonAreaFirstJet E n d l :=
  simonAreaAngularGradientSlot (chartCoordinateVariation a (EuclideanSpace.single c 1))

/-- Link volume times the normal projection in the ambient coordinate basis. -/
def simonAngularFluxWeight (A : LinkAtlas l Γ) (i : Fin A.count) (x : Vec l)
    (b c : Fin d) : ℝ :=
  Real.sqrt (linkChartMetric (A.param i) x).det *
    ((sphericalNormalFiber Γ (A.param i x)).starProjection (EuclideanSpace.single b 1)) c

/-- Coefficient of the ordinary coordinate derivative `∂ₐη_b` in the
chart volume form, for an arbitrary first-jet area covector. -/
def simonAngularFluxComponent (A : LinkAtlas l Γ) (i : Fin A.count) (x : Vec l)
    (Q : SimonAreaFirstJet E n d l →L[ℝ] ℝ) (a : Fin l) (b : Fin d) : ℝ :=
  Real.sqrt (linkChartMetric (A.param i) x).det *
    Q (simonAreaAngularGradientSlot (chartCoordinateVariation a
      ((sphericalNormalFiber Γ (A.param i x)).starProjection (EuclideanSpace.single b 1))))

private theorem coordExpansion (L : Vec d →L[ℝ] ℝ) (w : Vec d) :
    L w = ∑ c, w c * L (EuclideanSpace.single c 1) := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w).symm
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, smul_eq_mul] using h

/-- The full flux is a matrix multiplier applied to the fixed jet columns.
This applies verbatim to the covector with its model and linear terms removed. -/
theorem simonAngularFluxComponent_eq_sum (A : LinkAtlas l Γ) (i : Fin A.count) (x : Vec l)
    (Q : SimonAreaFirstJet E n d l →L[ℝ] ℝ) (a : Fin l) (b : Fin d) :
    simonAngularFluxComponent A i x Q a b =
      ∑ c, simonAngularFluxWeight A i x b c * Q (simonAngularFluxDirection a c) := by
  let R := smulRightL ℝ (Vec l) (Vec d) (EuclideanSpace.proj a)
  let L := (Q.comp simonAreaAngularGradientSlot.toContinuousLinearMap).comp R
  let N := (sphericalNormalFiber Γ (A.param i x)).starProjection
  change _ * L (N (EuclideanSpace.single b 1)) = _
  rw [coordExpansion, Finset.mul_sum]
  simp only [simonAngularFluxWeight, mul_assoc]
  rfl

private theorem scalarTaylorComp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : Y →L[ℝ] ℝ) (g : X → Y)
    (hg : DifferentiableAt ℝ g 0) (z : X) :
    (L ∘ g) z - (L ∘ g) 0 - fderiv ℝ (L ∘ g) 0 z =
      L (g z - g 0 - fderiv ℝ g 0 z) := by
  rw [(L.hasFDerivAt.comp (0 : X) hg.hasFDerivAt).fderiv, map_sub, map_sub]
  rfl

/-- At a fixed chart point the same weighted column combination is exactly
the Taylor remainder of the physical angular coefficient itself. -/
theorem simonAngularFluxComponent_taylorRemainder (A : LinkAtlas l Γ) (i : Fin A.count)
    (x : Vec l) (J : SimonAreaFirstJet E n d l → SimonAreaFirstJet E n d l →L[ℝ] ℝ)
    (hJ : DifferentiableAt ℝ J 0) (z : SimonAreaFirstJet E n d l) (a : Fin l) (b : Fin d) :
    let f := fun y => simonAngularFluxComponent A i x (J y) a b
    f z - f 0 - fderiv ℝ f 0 z =
      simonAngularFluxComponent A i x (J z - J 0 - fderiv ℝ J 0 z) a b := by
  intro f
  let w : SimonAreaFirstJet E n d l := simonAreaAngularGradientSlot (chartCoordinateVariation a
    ((sphericalNormalFiber Γ (A.param i x)).starProjection (EuclideanSpace.single b 1)))
  let T := Real.sqrt (linkChartMetric (A.param i) x).det • ContinuousLinearMap.apply ℝ ℝ w
  exact scalarTaylorComp T J hJ z

/-- Against any angular differential the coordinate flux recovers the full
weak pairing of the area partial with the normal-connection differential. -/
theorem simonAngularFluxComponent_pairing (A : LinkAtlas l Γ) (i : Fin A.count) (x : Vec l)
    (Q : SimonAreaFirstJet E n d l →L[ℝ] ℝ) (D : Vec l →L[ℝ] Vec d) :
    Real.sqrt (linkChartMetric (A.param i) x).det *
      Q (simonAreaAngularGradientSlot (((sphericalNormalFiber Γ (A.param i x)).starProjection).comp D)) =
    ∑ a, ∑ b, (D (EuclideanSpace.single a 1)) b * simonAngularFluxComponent A i x Q a b := by
  let N := (sphericalNormalFiber Γ (A.param i x)).starProjection
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  let T := Q.comp simonAreaAngularGradientSlot.toContinuousLinearMap
  change μ * T (N.comp D) = _
  conv_lhs => rw [← sum_chartCoordinateVariation (N.comp D), map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  let R := smulRightL ℝ (Vec l) (Vec d) (EuclideanSpace.proj a)
  let L := (T.comp R).comp N
  change μ * L (D (EuclideanSpace.single a 1)) = _
  rw [coordExpansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change μ * (_ * L (EuclideanSpace.single b 1)) = _ * (μ * L (EuclideanSpace.single b 1))
  ring

variable {k : ℕ} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- The physical shape coefficient splits into its divided-height term and
the sum of the coordinate angular fluxes against the ordinary coordinate
derivatives of every smooth normal test. The normalization retains the exact
radial power and link volume. -/
theorem shapeCoefficient_normalHeight_angularFlux (hk : k = l + 1) (i : Fin A.count)
    (u : SmoothNormalSection A) {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (p : SimonAnnularCenter n τ) (hb : (P.gauge p.val).2 ∈ U)
    (x : Vec l) (hx : x ∈ (A.param i).source)
    (hi : Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i)
      ((simonEuclideanChartCoords n hk).symm (p.val,x))))
    (hd : DifferentiableAt ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
      (P.realizedCovariantAreaFirstJet i p.val x)) :
    let η := fun y => (u.val (A.param i y)).val
    let Q := fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
      (P.realizedCovariantAreaFirstJet i p.val x)
    p.val.1 * P.shapeCoefficient hk (P.normalHeightShape u) i 0 (p.val,x) =
      p.val.1^l * (Real.sqrt (linkChartMetric (A.param i) x).det *
        Q (simonAreaDividedHeightSlot (η x)) +
        ∑ a, ∑ b, (fderiv ℝ η x (EuclideanSpace.single a 1)) b *
          simonAngularFluxComponent A i x Q a b) := by
  intro η Q
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  let N := (sphericalNormalFiber Γ (A.param i x)).starProjection
  let w : SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l := simonAreaDividedHeightSlot (η x) + simonAreaAngularGradientSlot (N.comp (fderiv ℝ η x))
  have hCov := hasDerivAt_density_slotRay hd.hasFDerivAt w
  have hPath : HasDerivAt (P.normalHeightJetDensityPath hk i u 0 p.val x) (Q w) 0 :=
    hCov.congr_of_eventuallyEq (Filter.Eventually.of_forall (P.normalHeightJetDensityPath_zero_eq_slotRay hk i u p x hx))
  have h := (P.hasDerivAt_normalHeightJetDensityPath hk i u hU hmodel p.property hx hb hi 0).unique hPath
  simp only [Fin.cases_zero] at h
  change _ / (p.val.1 ^ l * μ) = Q w at h
  have hden : p.val.1 ^ l * μ ≠ 0 := mul_ne_zero (pow_ne_zero _ p.property.1.1.ne')
    (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'
  rw [← simonAngularFluxComponent_pairing A i x Q (fderiv ℝ η x)]
  rw [(div_eq_iff hden).mp h, show Q w = _ from Q.map_add _ _]
  ring

end SimonPhysicalSlice
end
end Schauder.Analyticity
