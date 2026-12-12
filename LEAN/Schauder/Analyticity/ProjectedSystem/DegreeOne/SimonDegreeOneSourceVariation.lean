import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonDegreeOneEquation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTripleChartAreaVariation

/-! # The geometric meaning of the degree-one source -/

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
set_option maxRecDepth 4096

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

variable {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)

include hU hgeom hb

/-- The weighted degree-one source is the actual local area derivative
along a constant label perturbation. -/
theorem hasDerivAt_degreeOneSource (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (u : ↥(linkDegreeOneSubspace A k)) (i : Fin A.count) {z : Vec (k+n)}
    (hz : z ∈ simonEuclideanChartSource A n τ hk i) :
    HasDerivAt (fun t => regularChartJacobian (fderiv ℝ
        (P.tripleVariationChart hk i (fun _ => 0) (fun _ => (0,u)) t) z))
      (P.shapeCoefficient hk (P.degreeOneVelocity u) i 0 (simonEuclideanChartCoords n hk z)) 0 := by
  let V : Point n → C(Γ,Vec d) := fun _ => 0
  let G : Point n → Vec d × ↥(linkDegreeOneSubspace A k) := fun _ => (0,u)
  have hd := P.hasDerivAt_fderiv_tripleVariationChart hk i V G hU hgeom hb
    (contDiffOn_const (c := (0:Vec d))) contDiffOn_const hz
  have hi := (P.euclideanLinkChart_smooth_fullRank hk i (E.smooth_immersion i) hz).2
  have hdiff : DifferentiableAt ℝ regularChartJacobian (fderiv ℝ (P.tripleVariationChart hk i V G 0) z) := by
    rw [P.tripleVariationChart_zero]
    exact (analyticAt_regularChartJacobian hi).differentiableAt
  have h := HasFDerivAt.comp_hasDerivAt (l := regularChartJacobian)
    (f := fun t => fderiv ℝ (P.tripleVariationChart hk i V G t) z) 0 hdiff.hasFDerivAt hd
  have hvel : P.tripleVelocityChart hk i V G = simonEuclideanVelocity A hk i (P.degreeOneVelocity u) := rfl
  rw [hvel] at h
  simpa only [Function.comp_def, V, G, shapeCoefficient, ContinuousLinearEquiv.symm_apply_apply, simonShapeFrameVariation,
    Fin.cases_zero, P.tripleVariationChart_zero] using! h

end SimonPhysicalSlice
end Schauder.Analyticity
