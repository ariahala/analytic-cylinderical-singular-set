import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTripleVariationVelocity
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonEmbeddedSupportChart
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartNonlinearAreaVariation

/-! # Differentiating physical chart area under the actual three-field variation -/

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

variable (hk : k = l+1) (i : Fin A.count)
variable (δh : Point n → C(Γ,Vec d)) (δg : Point n → Vec d × ↥(linkDegreeOneSubspace A k))

/-- The varied physical parametrization on a Euclidean link chart. -/
noncomputable def tripleVariationChart (t : ℝ) (z : Vec (k+n)) : Vec (d+n) :=
  let w := simonEuclideanChartCoords n hk z
  P.tripleVariationPath δh δg t w.1 (A.param i w.2)

/-- The full physical variation velocity expressed in the Euclidean source. -/
noncomputable def tripleVelocityChart (z : Vec (k+n)) : Vec (d+n) :=
  let w := simonEuclideanChartCoords n hk z
  P.tripleVariationVelocity δh δg w.1 (A.param i w.2)

@[simp] theorem tripleVariationChart_zero :
    P.tripleVariationChart hk i δh δg 0 = P.euclideanLinkChart hk i := by
  funext z
  exact P.tripleVariationPath_zero δh δg _ _

variable {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
  (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v)
  (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
  (hδh : ContDiffOn ℝ ∞ (fun w : Point n × Vec l => δh w.1 (A.param i w.2))
    ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source))
  (hδg : ContDiffOn ℝ ∞ δg (Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ))

include hU hgeom hb in
theorem hasDerivAt_tripleVariationChart {z : Vec (k+n)} (hz : z ∈ simonEuclideanChartSource A n τ hk i) :
    HasDerivAt (fun t => P.tripleVariationChart hk i δh δg t z) (P.tripleVelocityChart hk i δh δg z) 0 :=
  P.hasDerivAt_tripleVariationPath δh δg hU hgeom _ (hb ⟨_,hz.1⟩) _

include hU hgeom hb hδh hδg in
theorem contDiffAt_tripleVariationChart {z : Vec (k+n)} (hz : z ∈ simonEuclideanChartSource A n τ hk i) :
    ContDiffAt ℝ ∞ (Function.uncurry (P.tripleVariationChart hk i δh δg)) (0,z) := by
  let T := simonEuclideanChartCoords n hk
  have hop : IsOpen (Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) := isOpen_Ioo.prod isOpen_ball
  have hw : T z ∈ (Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source := hz
  have h := P.contDiffAt_tripleVariationPath δh δg hU hgeom i
    (simonBase_subset_iUnion_physicalAnnularBaseBall τ hw.1) hw.2 (hb ⟨(T z).1,hw.1⟩)
    (hδh.contDiffAt ((hop.prod (A.param i).open_source).mem_nhds hw)) (hδg.contDiffAt (hop.mem_nhds hw.1))
  have hpre : ContDiffAt ℝ ∞ (fun w : ℝ × Vec (k+n) => (T w.2,w.1)) (0,z) :=
    (T.contDiff.contDiffAt.comp _ contDiffAt_snd).prodMk contDiffAt_fst
  exact h.comp (0,z) (f := fun w : ℝ × Vec (k+n) => (T w.2,w.1)) hpre

include hU hgeom hb hδh hδg in
/-- The first variation of the entire spatial differential of the physical
chart is the differential of the explicit three-field velocity. -/
theorem hasDerivAt_fderiv_tripleVariationChart {z : Vec (k+n)} (hz : z ∈ simonEuclideanChartSource A n τ hk i) :
    HasDerivAt (fun t => fderiv ℝ (P.tripleVariationChart hk i δh δg t) z)
      (fderiv ℝ (P.tripleVelocityChart hk i δh δg) z) 0 := by
  apply hasDerivAt_chartFDeriv_of_velocity _ _
    ((P.contDiffAt_tripleVariationChart hk i δh δg hU hgeom hb hδh hδg hz).of_le (by simp))
  filter_upwards [(isOpen_simonEuclideanChartSource A n τ hk i).mem_nhds hz] with w hw
  exact P.hasDerivAt_tripleVariationChart hk i δh δg hU hgeom hb hw

variable {D : AnnularChartCover A} {smallness distortion : ℝ}

include hU hgeom hb hδh hδg in
/-- The area of a measurable part of a compact physical chart patch is
differentiable along the nonlinear three-field path, with the ordinary
Jacobian differential paired with the actual velocity's spatial derivative. -/
theorem EmbeddedRegularSlice.hasDerivAt_integral_tripleVariationChart
    (E : P.EmbeddedRegularSlice D smallness distortion) {B K : Set (Vec (k+n))}
    (hB : MeasurableSet B) (hBK : B ⊆ K) (hK : IsCompact K) (hKΩ : K ⊆ simonEuclideanChartSource A n τ hk i) :
    HasDerivAt (fun t => ∫ z in B, regularChartJacobian (fderiv ℝ (P.tripleVariationChart hk i δh δg t) z))
      (∫ z in B, fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) z)
        (fderiv ℝ (P.tripleVelocityChart hk i δh δg) z)) 0 := by
  let f := P.tripleVariationChart hk i δh δg
  let V := P.tripleVelocityChart hk i δh δg
  have hf (z) (hz : z ∈ K) : ContDiffAt ℝ 2 (Function.uncurry f) (0,z) :=
    (P.contDiffAt_tripleVariationChart hk i δh δg hU hgeom hb hδh hδg (hKΩ hz)).of_le (by simp)
  have hV (z) (hz : z ∈ K) : ∀ᶠ w in 𝓝 z, HasDerivAt (fun t => f t w) (V w) 0 := by
    filter_upwards [(isOpen_simonEuclideanChartSource A n τ hk i).mem_nhds (hKΩ hz)] with w hw
    exact P.hasDerivAt_tripleVariationChart hk i δh δg hU hgeom hb hw
  have hi (z) (hz : z ∈ K) : Function.Injective (fderiv ℝ (f 0) z) := by
    rw [show f 0 = P.euclideanLinkChart hk i from P.tripleVariationChart_zero hk i δh δg]
    exact (P.euclideanLinkChart_smooth_fullRank hk i (E.smooth_immersion i) (hKΩ hz)).2
  simpa only [f,V,tripleVariationChart_zero] using
    hasDerivAt_integral_regularChartJacobian_nonlinear f V hB hBK hK hf hV hi

end SimonPhysicalSlice

end Schauder.Analyticity
