import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonIntrinsicCurrentChartInvariant
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonIntrinsicDegreeOneEquation

/-! # Chart and partition independence of the intrinsic degree-one equations -/

namespace Schauder.Analyticity

set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000

open Filter Metric MeasureTheory Set
open scoped Topology ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- The independent label-value derivative of the relative Gram density
at a fixed physical point is independent of the angular chart. -/
theorem deriv_degreeOneValueJetDensityPath_eq (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U) (u : ↥(linkDegreeOneSubspace A k))
    {i j : Fin A.count} {x y : Vec l} (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source)
    (he : A.param i x = A.param j y) :
    deriv (P.degreeOneValueJetDensityPath hk i p.val x u) 0 = deriv (P.degreeOneValueJetDensityPath hk j p.val y u) 0 := by
  let T := simonEuclideanChartCoords n hk
  have hy' : (p.val,y) ∈ (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param j).source := ⟨p.property,hy⟩
  have hWy := (P.contDiffOn_degreeOneVelocity hU hm hb u j).contDiffAt
    (((isOpen_Ioo.prod isOpen_ball).prod (A.param j).open_source).mem_nhds hy')
  have hW : DifferentiableAt ℝ (simonEuclideanVelocity A hk j (P.degreeOneVelocity u)) (T.symm (p.val,y)) := by
    let F := fun z : Point n × Vec l => P.degreeOneVelocity u z.1 (A.param j z.2)
    have hF : DifferentiableAt ℝ F (T (T.symm (p.val,y))) := by
      rw [T.apply_symm_apply]; exact hWy.differentiableAt (by simp)
    exact hF.comp (T.symm (p.val,y)) T.differentiableAt
  have h := E.shapeCoefficient_div_chartDensity_eq hk (P.degreeOneVelocity u) p hx hy he hW 0
  rw [(P.hasDerivAt_degreeOneValueJetDensityPath E hk i hU hm hb p.property hx u).deriv,
      (P.hasDerivAt_degreeOneValueJetDensityPath E hk j hU hm hb p.property hy u).deriv]
  simpa only [div_div, mul_comm (Real.sqrt (linkChartMetric (A.param i) x).det),
    mul_comm (Real.sqrt (linkChartMetric (A.param j) y).det)] using congrArg (· / p.val.1^l) h

/-- Both intrinsic degree-one coefficients agree for arbitrary choices of
the precompact angular partition. -/
theorem intrinsicDegreeOneCoefficients_eq_of_cover (E : P.EmbeddedRegularSlice D smallness distortion)
    (D' D'' : AnnularChartCover A) (hk : k = l+1) (p : SimonAnnularCenter n τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U) (u : ↥(linkDegreeOneSubspace A k)) :
    (∀ j, P.intrinsicDegreeOneCurrent D' hk u j p.val = P.intrinsicDegreeOneCurrent D'' hk u j p.val) ∧
      P.intrinsicDegreeOneSource D' hk u p.val = P.intrinsicDegreeOneSource D'' hk u p.val := by
  constructor
  · intro b
    apply congrArg (fun g : Γ → ℝ => ∫ θ, g θ ∂A.riemannianVolume)
    exact simonPrecompactAngularFunction_eq_of_compatible D' D'' _
      (fun _ _ _ _ hx hy he => E.deriv_labelJetDensityPath_eq hk p hU hm (hb p) u b hx hy he)
  · apply congrArg (fun g : Γ → ℝ => ∫ θ, g θ ∂A.riemannianVolume)
    exact simonPrecompactAngularFunction_eq_of_compatible D' D'' _
      (fun _ _ _ _ hx hy he => E.deriv_degreeOneValueJetDensityPath_eq hk p hU hm hb u hx hy he)

end SimonPhysicalSlice.EmbeddedRegularSlice
end Schauder.Analyticity
