import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighHeightVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartHeightJetVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTripleChartAreaVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonIntrinsicVariation

/-! # The full chart Euler equation of the transported physical height -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- Chart representative of the actual moving polar transport of a height. -/
noncomputable def heightTransportChart (hk : k = l+1) (i : Fin A.count) (x : Vec (k+n)) :
    Vec d →L[ℝ] Vec (d+n) :=
  let w := simonEuclideanChartCoords n hk x
  P.heightVariationTransport w.1 (A.param i w.2)

theorem contDiffAt_heightTransportChart (hk : k = l+1) (i : Fin A.count)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    {x : Vec (k+n)} (hx : x ∈ simonEuclideanChartSource A n τ hk i)
    (hb : (P.gauge (simonEuclideanChartCoords n hk x).1).2 ∈ U) :
    ContDiffAt ℝ ∞ (P.heightTransportChart hk i) x := by
  obtain ⟨_,_,_,hg⟩ := hmodel
  let T := simonEuclideanChartCoords n hk
  let Z (y : Vec (k+n)) := ((P.gauge (T y).1).2,(T y).2)
  let L := (splitCoords d n).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Vec d) (Vec n))
  have ho := isOpen_iUnion_physicalAnnularBaseBall (fun p : SimonAnnularCenter n τ => p.val)
  have hp := simonBase_subset_iUnion_physicalAnnularBaseBall τ hx.1
  have hG := (P.gauge_smooth.contDiffAt (ho.mem_nhds hp)).comp x (T.contDiff.contDiffAt.fst)
  have hZ : ContDiffAt ℝ ∞ Z x := hG.snd.prodMk T.contDiff.contDiffAt.snd
  have hZx : Z x ∈ U ×ˢ (A.param i).source := ⟨hb,hx.2⟩
  have htr := ((hg.2.2.1 i).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds hZx)).comp x (f := Z) hZ
  exact (ContinuousLinearMap.compL ℝ (Vec d) (Vec d) (Vec (d+n)) L).contDiff.contDiffAt.comp x
    (f := fun y => linkPolarNormalTransportAt (v (Z y).1) (A.param i (Z y).2)) htr

/-- When only the height varies, the perturbed chart is its original position
plus the pointwise polar transport of the prescribed height perturbation. -/
theorem tripleVariationChart_height (hk : k = l+1) (i : Fin A.count) (η : Point n → C(Γ,Vec d))
    (t : ℝ) (x : Vec (k+n)) :
    let w := simonEuclideanChartCoords n hk x
    P.tripleVariationChart hk i η 0 t x =
      P.euclideanLinkChart hk i x + P.heightTransportChart hk i x (t • η w.1 (A.param i w.2)) := by
  intro w
  rw [map_smul]
  exact (P.tripleVariationPath_height η t w.1 (A.param i w.2)).trans
    (congrArg (fun y => y + t • P.heightTransportChart hk i x (η w.1 (A.param i w.2)))
      (P.tripleVariationPath_zero η 0 w.1 (A.param i w.2)))

/-- The local height-jet density is exactly the ordinary chart area evaluated
on the true nonlinear three-field reconstruction along a pure height perturbation. -/
theorem transportedHeightJetArea_eq_tripleVariationChart (hk : k = l+1) (i : Fin A.count)
    (η : Point n → C(Γ,Vec d)) (t : ℝ) {x : Vec (k+n)}
    (hf : DifferentiableAt ℝ (P.euclideanLinkChart hk i) x)
    (hT : DifferentiableAt ℝ (P.heightTransportChart hk i) x)
    (hη : DifferentiableAt ℝ (fun z : Vec (k+n) =>
      let w := simonEuclideanChartCoords n hk z
      t • η w.1 (A.param i w.2)) x) :
    let H := fun z : Vec (k+n) =>
      let w := simonEuclideanChartCoords n hk z
      t • η w.1 (A.param i w.2)
    transportedHeightJetArea (P.euclideanLinkChart hk i) (P.heightTransportChart hk i) x (H x) (fderiv ℝ H x) =
      regularChartJacobian (fderiv ℝ (P.tripleVariationChart hk i η 0 t) x) := by
  intro H
  rw [transportedHeightJetArea_eq _ _ H hf hT hη]
  have he : P.tripleVariationChart hk i η 0 t = fun y =>
      P.euclideanLinkChart hk i y + P.heightTransportChart hk i y (H y) :=
    funext (fun y => P.tripleVariationChart_height hk i η t y)
  rw [he]

variable {P} {D : AnnularChartCover A} {smallness distortion : ℝ}

/-- In each regular physical chart the Euler expression of the true height
value and gradient vanishes pointwise. The divergence includes all angular,
radial and axial coordinates, and the polar transport is differentiated. -/
theorem EmbeddedRegularSlice.eulerLagrange_transportedHeight (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) (i : Fin A.count)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    {x : Vec (k+n)} (hx : x ∈ simonEuclideanChartSource A n τ hk i)
    (hb : (P.gauge (simonEuclideanChartCoords n hk x).1).2 ∈ U) (w : Vec d) :
    let e := transportedHeightJetArea (P.euclideanLinkChart hk i) (P.heightTransportChart hk i)
    ∑ j, chartPartial j (fun y => fderiv ℝ (fun G => e y 0 G) 0 (chartCoordinateVariation j w)) x =
      fderiv ℝ (fun a => e x a 0) 0 w := by
  intro e
  have hf := P.euclideanLinkChart_smooth_fullRank hk i (E.smooth_immersion i) hx
  exact transportedHeightJetArea_eulerLagrange _ _ (hf.1.of_le (by simp)) hf.2
    ((P.contDiffAt_heightTransportChart hk i hU hmodel hx hb).differentiableAt (by simp))
    (E.eulerLagrange_euclideanLinkChart hM hk p₀ i x hx) w

end SimonPhysicalSlice
end Schauder.Analyticity
