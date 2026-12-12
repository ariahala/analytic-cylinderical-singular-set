import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonDegreeOneSourceVariation
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonDegreeOneTrialJet

/-! # The degree-one source as the independent label derivative of the area -/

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



set_option maxHeartbeats 1150000
set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 100000

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- Differentiating only the independent label value in the jet density
gives the zeroth-order coefficient in the physical degree-one equation. -/
theorem hasDerivAt_degreeOneValueJetDensityPath (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (i : Fin A.count) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
    {p : Point n} {x : Vec l} (hp : p ∈ Ioo 0 (τ/16) ×ˢ ball 0 τ) (hx : x ∈ (A.param i).source)
    (u : ↥(linkDegreeOneSubspace A k)) :
    HasDerivAt (P.degreeOneValueJetDensityPath hk i p x u)
      (P.shapeCoefficient hk (P.degreeOneVelocity u) i 0 (p,x) /
        (p.1^l * Real.sqrt (linkChartMetric (A.param i) x).det)) 0 := by
  let T := simonEuclideanChartCoords n hk
  let z := T.symm (p,x)
  have hT : T z = (p,x) := T.apply_symm_apply _
  have hz : z ∈ simonEuclideanChartSource A n τ hk i := by
    change T z ∈ (Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source
    rw [hT]
    exact ⟨hp,hx⟩
  have hraw := P.hasDerivAt_degreeOneSource hU hgeom hb E hk u i hz
  change HasDerivAt _ (P.shapeCoefficient hk (P.degreeOneVelocity u) i 0 (T z)) 0 at hraw
  rw [hT] at hraw
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, (P.gauge p).2+s • u ∈ U := by
    apply (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
    simpa using hU.mem_nhds (hb ⟨p,hp⟩)
  apply (hraw.div_const _).congr_of_eventuallyEq
  filter_upwards [hnear] with s hs
  rw [P.jacobian_constantLabelVariation_eq hk i hU hgeom hp hx u s hs]
  field_simp [(Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne', hp.1.1.ne']

end SimonPhysicalSlice
end Schauder.Analyticity
