import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanGramFrame
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceTangentModelAnalytic

/-! # The normalized Euclidean area density in Simon's first jet variables -/

namespace Schauder.Analyticity

open Set Metric

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The Euclidean columns of the scaled first derivative, written in the
center derivative `a`, scaled label derivative `t`, divided height `q`,
base height derivative `h`, and angular divided height derivative `w`. -/
def simonSliceEuclideanJetFrame (A : LinkAtlas l Γ) (v : E → NormalSection Γ)
    (hk : k = l+1) (i : Fin A.count) (x : Vec l) (β : E)
    (a : Point n →L[ℝ] Vec d) (t : Point n →L[ℝ] E) (q : Vec d)
    (h : Point n →L[ℝ] Vec d) (w : Vec l →L[ℝ] Vec d)
    (j : Fin (k+n)) : Vec (d+n) :=
  let uξ := simonEuclideanChartCoords n hk (EuclideanSpace.single j 1)
  (splitCoords d n).symm
    (simonSliceBaseTangent v (A.param i x) β (a uξ.1) (t uξ.1) q (h uξ.1) uξ.1 +
      simonSliceAngularTangent A v i x β q (w uξ.2) uξ.2)

/-- The normalized area density, before multiplication by the conical power
of the radius. -/
def simonSliceEuclideanJetDensity (A : LinkAtlas l Γ) (v : E → NormalSection Γ)
    (hk : k = l+1) (i : Fin A.count) (x : Vec l) (β : E)
    (a : Point n →L[ℝ] Vec d) (t : Point n →L[ℝ] E) (q : Vec d)
    (h : Point n →L[ℝ] Vec d) (w : Vec l →L[ℝ] Vec d) : ℝ :=
  Real.sqrt (Matrix.gram ℝ (simonSliceEuclideanJetFrame A v hk i x β a t q h w)).det

set_option synthInstance.maxHeartbeats 100000 in
/-- For the actual normal-graph family and its polar transport, the normalized
Gram density is analytic in any analytic family of fiber first jets through
a point where the frame has positive Gram determinant. -/
theorem analyticAt_simonSliceEuclideanJetDensity
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {U : Set E} (hU : IsOpen U) (height : U → SmoothNormalSection A)
    (v : E → NormalSection Γ) (hv : ∀ b : U, v b.val = (height b).val)
    (hk : k = l+1) (i : Fin A.count) {K : Set (Vec l)} (hK : IsCompact K)
    (hsrc : K ⊆ (A.param i).source)
    (hHeight : analyticNormalSectionJetsOnChart A U height i K)
    (hTransport : analyticNormalSectionPolarTransportJetsOnChart A U height i K)
    {x : Vec l} (hx : x ∈ K) {β : Z → E} {z : Z} (hz : β z ∈ U)
    {a h : Z → Point n →L[ℝ] Vec d} {t : Z → Point n →L[ℝ] E}
    {q : Z → Vec d} {w : Z → Vec l →L[ℝ] Vec d}
    (hβ : AnalyticAt ℝ β z) (ha : AnalyticAt ℝ a z) (ht : AnalyticAt ℝ t z)
    (hq : AnalyticAt ℝ q z) (hh : AnalyticAt ℝ h z) (hw : AnalyticAt ℝ w z)
    (hpos : 0 < (Matrix.gram ℝ (simonSliceEuclideanJetFrame A v hk i x
      (β z) (a z) (t z) (q z) (h z) (w z))).det) :
    AnalyticAt ℝ (fun y => simonSliceEuclideanJetDensity A v hk i x
      (β y) (a y) (t y) (q y) (h y) (w y)) z := by
  let frame (y : Z) := simonSliceEuclideanJetFrame A v hk i x
    (β y) (a y) (t y) (q y) (h y) (w y)
  change AnalyticAt ℝ (fun y => Real.sqrt (Matrix.gram ℝ (frame y)).det) z
  refine analyticAt_sqrt_gram_det (v := fun j y => frame y j) ?_ hpos
  intro j
  let uξ := simonEuclideanChartCoords n hk (EuclideanSpace.single j 1)
  have hD := analyticAt_linkDirection_chart hsphere hU height v hv i hK hsrc hHeight hx hz uξ.2
  have hT := analyticAt_linkPolarNormalTransportAt_chart hU height v hv i hTransport hx hz uξ.2
  have ha₀ : AnalyticAt ℝ (fun y => a y uξ.1) z :=
    AnalyticAt.comp (f := a) ((ContinuousLinearMap.apply ℝ (Vec d) uξ.1).analyticAt _) ha
  have ht₀ : AnalyticAt ℝ (fun y => t y uξ.1) z :=
    AnalyticAt.comp (f := t) ((ContinuousLinearMap.apply ℝ E uξ.1).analyticAt _) ht
  have hh₀ : AnalyticAt ℝ (fun y => h y uξ.1) z :=
    AnalyticAt.comp (f := h) ((ContinuousLinearMap.apply ℝ (Vec d) uξ.1).analyticAt _) hh
  have hw₀ : AnalyticAt ℝ (fun y => w y uξ.2) z :=
    AnalyticAt.comp (f := w) ((ContinuousLinearMap.apply ℝ (Vec d) uξ.2).analyticAt _) hw
  have hbase := analyticAt_simonSliceBaseTangent v (A.param i x) uξ.1
    hβ ha₀ ht₀ hq hh₀ hD.1 hT.1
  have hang := analyticAt_simonSliceAngularTangent (n := n) A v i x uξ.2 hβ hq hw₀ hD.2 hT.1 hT.2
  exact ((splitCoords d n).symm.toContinuousLinearMap.analyticAt _).comp (hbase.add hang)

section Physical

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

set_option synthInstance.maxHeartbeats 100000 in
/-- The area Jacobian of the actual chart is the density of its realized first
jets multiplied by the conical radial factor. -/
theorem SimonPhysicalSlice.regularChartJacobian_euclideanLinkChart_eq_jetDensity
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hk : k = l+1) (i : Fin A.count)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    {z : Vec (k+n)} (hz : z ∈ simonEuclideanChartSource A n τ hk i)
    (hb : (P.gauge (simonEuclideanChartCoords n hk z).1).2 ∈ U) :
    let p := (simonEuclideanChartCoords n hk z).1
    let x := (simonEuclideanChartCoords n hk z).2
    regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) z) =
      p.1 ^ l * simonSliceEuclideanJetDensity A v hk i x (P.gauge p).2
        (fderiv ℝ (fun y => (P.gauge y).1) p) (p.1 • fderiv ℝ (fun y => (P.gauge y).2) p)
        (P.dividedHeight p (A.param i x)) (fderiv ℝ (fun y => P.height y (A.param i x)) p)
        (fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x) := by
  intro p x
  rw [P.regularChartJacobian_euclideanLinkChart_eq hk i hz]
  congr 1
  have hframe :
      (fun j : Fin (k+n) => (P.euclideanNormalizedDifferential hk i z) (EuclideanSpace.single j 1)) =
        simonSliceEuclideanJetFrame A v hk i x (P.gauge p).2
          (fderiv ℝ (fun y => (P.gauge y).1) p) (p.1 • fderiv ℝ (fun y => (P.gauge y).2) p)
          (P.dividedHeight p (A.param i x)) (fderiv ℝ (fun y => P.height y (A.param i x)) p)
          (fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x) := by
    funext j
    simpa only [simonSliceEuclideanJetFrame, smul_apply] using
      P.euclideanNormalizedDifferential_apply hk i hU hmodel hz hb (EuclideanSpace.single j 1)
  unfold regularChartJacobian simonSliceEuclideanJetDensity
  rw [hframe]

end Physical

end

end Schauder.Analyticity
