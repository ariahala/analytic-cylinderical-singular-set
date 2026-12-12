import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonShapeBalance
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTripleChartAreaVariation

/-! # Pointwise balance in each degree-one link direction -/

namespace Schauder.Analyticity

open Metric Set Filter MeasureTheory
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}



set_option maxHeartbeats 1100000
set_option cleanup.letToHave false
set_option maxRecDepth 1024

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The physical velocity of changing the link label in a fixed degree-one
direction, keeping height and center fixed. Both the link direction and the
polar transport of the current height change. -/
noncomputable def degreeOneVelocity (u : ↥(linkDegreeOneSubspace A k)) (p : Point n) (θ : Γ) : Vec (d+n) :=
  P.tripleVariationVelocity (fun _ => 0) (fun _ => (0,u)) p θ

theorem degreeOneVelocity_eq (u : ↥(linkDegreeOneSubspace A k)) (p : Point n) (θ : Γ) :
    P.degreeOneVelocity u p θ = (splitCoords d n).symm
      (p.1 • fderiv ℝ (fun b => linkDirection (v b) θ) (P.gauge p).2 u +
        (fderiv ℝ (fun b => linkPolarNormalTransportAt (v b) θ) (P.gauge p).2 u) (P.height p θ), 0) := by
  simp [degreeOneVelocity, tripleVariationVelocity]

variable {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)

include hU hgeom hb

/-- The degree-one velocity is jointly smooth in physical base and angle. -/
theorem contDiffOn_degreeOneVelocity (u : ↥(linkDegreeOneSubspace A k)) (i : Fin A.count) :
    ContDiffOn ℝ ∞ (fun z : Point n × Vec l => P.degreeOneVelocity u z.1 (A.param i z.2))
      ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source) := by
  let base := Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ
  have ho : IsOpen base := isOpen_Ioo.prod isOpen_ball
  intro z hz
  have hnear := (ho.prod (A.param i).open_source).mem_nhds hz
  let V : Point n → C(Γ,Vec d) := fun _ => 0
  let G : Point n → Vec d × ↥(linkDegreeOneSubspace A k) := fun _ => (0,u)
  have h := P.contDiffAt_tripleVariationVelocity V G hU hgeom i
    (simonBase_subset_iUnion_physicalAnnularBaseBall τ hz.1) hz.2 (hb ⟨z.1,hz.1⟩)
    (contDiffAt_const (c := (0:Vec d))) contDiffAt_const
  apply h.contDiffWithinAt.congr_of_eventuallyEq _ _
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (P.hasDerivAt_tripleVariationPath V G hU hgeom w.1 (hb ⟨w.1,hw.1⟩) (A.param i w.2)).deriv.symm
  · exact (P.hasDerivAt_tripleVariationPath V G hU hgeom z.1 (hb ⟨z.1,hz.1⟩) (A.param i z.2)).deriv.symm

/-- For each degree-one variation the divergence of the angularly integrated
weighted flux equals its zeroth-order source on the complete positive-radius
base. Both coefficients are calculated from the actual surface Jacobian. -/
theorem EmbeddedRegularSlice.divergence_degreeOneCurrent_eq_source
    (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1)
    (p : SimonAnnularCenter n τ) (u : ↥(linkDegreeOneSubspace A k)) :
    ∑ j : Fin (n+1), dirDeriv (coordDir n j)
      (P.weightedShapeCoefficient D hk (P.degreeOneVelocity u) j.succ) p.val =
      P.weightedShapeCoefficient D hk (P.degreeOneVelocity u) 0 p.val :=
  E.divergence_weightedShapeCoefficient hM hk p (P.degreeOneVelocity u)
    (P.contDiffOn_degreeOneVelocity hU hgeom hb u) p

end SimonPhysicalSlice
end Schauder.Analyticity
