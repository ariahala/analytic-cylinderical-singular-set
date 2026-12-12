import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFluxFormula
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonIntrinsicCurrentChartInvariant
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonIntrinsicHighHeightEquation

/-! # Intrinsic value and normal-connection pairings in the physical height equation

The normal projection of a constant ambient vector through its own normal value
has zero covariant derivative at the chosen point. Testing with that field
isolates the divided-height partial of the covariant area density. Subtracting
this test from the full first variation isolates the angular partial. Both
expressions therefore agree across charts, including the contribution of the
derivative of the moving normal projection to the divided-height partial.
-/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped ContDiff Topology

open private coordExpansion from Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFluxFormula
open private LinkAtlas.isFiniteMeasure_riemannianVolume from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
open private fderiv_apply_fixed from Schauder.Geometry.Link.Jets.LinkProjectedDerivative

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}

/-- The projected ambient constant through a normal value is covariantly
stationary at that point. -/
theorem normalDerivative_linkTranslationSection_eq_zero (i : Fin A.count) {x : Vec l}
    (hx : x ∈ (A.param i).source) (w : sphericalNormalFiber Γ (A.param i x)) :
    (sphericalNormalFiber Γ (A.param i x)).starProjection.comp
      (fderiv ℝ (fun z => ((linkTranslationSection A hsphere w.val).val (A.param i z)).val) x) = 0 := by
  let N := fun z => (sphericalNormalFiber Γ (A.param i z)).starProjection
  have hN : DifferentiableAt ℝ N x :=
    (A.contDiffAt_sphericalNormalProjection hsphere hx 1).differentiableAt (by decide)
  ext ξ : 1
  change N x (fderiv ℝ (fun z => N z w.val) x ξ) = 0
  rw [fderiv_apply_fixed hN]
  exact fderiv_projection_image_to_kernel hN (fun z v =>
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ v))
    ξ (Submodule.starProjection_eq_self_iff.mpr w.property)

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The value and angular part of the physical height variation, per unit
reference link volume, with the radius scaling of the independent area jet. -/
def normalHeightSourcePairing (hk : k = l+1) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : Point n) (x : Vec l) : ℝ :=
  (p.1 / p.1^l) * (P.shapeCoefficient hk (P.normalHeightShape u) i 0 (p,x) /
    Real.sqrt (linkChartMetric (A.param i) x).det)

/-- Test of the divided-height partial on the value of a smooth normal section. -/
def normalHeightValuePairing (hk : k = l+1) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : Point n) (x : Vec l) : ℝ :=
  P.normalHeightSourcePairing hk (linkTranslationSection A hsphere (u.val (A.param i x)).val) i p x

/-- Test of the angular partial on the normal-connection derivative of a
smooth normal section. -/
def normalHeightAngularPairing (hk : k = l+1) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : Point n) (x : Vec l) : ℝ :=
  P.normalHeightSourcePairing hk u i p x - P.normalHeightValuePairing hk u i p x

/-- The intrinsic divided-height partial paired with the value of a normal test. -/
def intrinsicHeightValuePairing (D : AnnularChartCover A) (hk : k = l+1)
    (u : SmoothNormalSection A) (p : Point n) : Γ → ℝ :=
  simonPrecompactAngularFunction D (fun j => P.normalHeightValuePairing hk u (D.index j) p)

/-- The intrinsic angular partial paired with the covariant derivative of a normal test. -/
def intrinsicHeightAngularPairing (D : AnnularChartCover A) (hk : k = l+1)
    (u : SmoothNormalSection A) (p : Point n) : Γ → ℝ :=
  simonPrecompactAngularFunction D (fun j => P.normalHeightAngularPairing hk u (D.index j) p)

variable {P} {D : AnnularChartCover A} {smallness distortion : ℝ}
namespace EmbeddedRegularSlice

set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

private theorem fullRankAt (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i) ((simonEuclideanChartCoords n hk).symm (p.val,x))) := by
  apply (P.euclideanLinkChart_smooth_fullRank hk i (E.smooth_immersion i) _).2
  change (simonEuclideanChartCoords n hk) ((simonEuclideanChartCoords n hk).symm (p.val,x)) ∈
    (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param i).source
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨p.property,hx⟩

private theorem parallel_covector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : SimonAreaFirstJet F n d l →L[ℝ] ℝ) {a b : Vec d} (h : a = b)
    {G : Vec l →L[ℝ] Vec d} (hG : G = 0) :
    Q (simonAreaDividedHeightSlot a) + Q (simonAreaAngularGradientSlot G) = Q (simonAreaDividedHeightSlot b) := by
  subst b
  subst G
  simp only [map_zero,add_zero]

theorem normalHeightSourcePairing_eq_of_overlap (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U) (u : SmoothNormalSection A)
    {i j : Fin A.count} {x y : Vec l} (hx : x ∈ (A.param i).source)
    (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y) :
    P.normalHeightSourcePairing hk u i p.val x = P.normalHeightSourcePairing hk u j p.val y := by
  let T := simonEuclideanChartCoords n hk
  have hd := ((P.contDiffOn_normalHeightShape hk hU hm hb u j).contDiffAt
    (((isOpen_Ioo.prod isOpen_ball).prod (A.param j).open_source).mem_nhds
      (show (p.val,y) ∈ _ from ⟨p.property,hy⟩))).differentiableAt (by simp)
  have hT : T (T.symm (p.val,y)) = (p.val,y) := T.apply_symm_apply _
  have hW : DifferentiableAt ℝ (simonEuclideanVelocity A hk j (P.normalHeightShape u))
      (T.symm (p.val,y)) :=
    (hT.symm ▸ hd).comp _ T.differentiableAt
  exact congrArg ((p.val.1 / p.val.1^l) * ·)
    (E.shapeCoefficient_div_chartDensity_eq hk _ p hx hy he hW 0)

theorem normalHeightValuePairing_eq_of_overlap (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U) (u : SmoothNormalSection A)
    {i j : Fin A.count} {x y : Vec l} (hx : x ∈ (A.param i).source)
    (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y) :
    P.normalHeightValuePairing hk u i p.val x = P.normalHeightValuePairing hk u j p.val y := by
  unfold normalHeightValuePairing
  rw [he]
  exact E.normalHeightSourcePairing_eq_of_overlap hk p hU hm hb _ hx hy he

theorem normalHeightAngularPairing_eq_of_overlap (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U) (u : SmoothNormalSection A)
    {i j : Fin A.count} {x y : Vec l} (hx : x ∈ (A.param i).source)
    (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y) :
    P.normalHeightAngularPairing hk u i p.val x = P.normalHeightAngularPairing hk u j p.val y := by
  exact congrArg₂ (· - ·) (E.normalHeightSourcePairing_eq_of_overlap hk p hU hm hb u hx hy he)
    (E.normalHeightValuePairing_eq_of_overlap hk p hU hm hb u hx hy he)

theorem normalHeightSourcePairing_eq_covector (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : (P.gauge p.val).2 ∈ U) (u : SmoothNormalSection A) (i : Fin A.count)
    {x : Vec l} (hx : x ∈ (A.param i).source)
    (hd : DifferentiableAt ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
      (P.realizedCovariantAreaFirstJet i p.val x)) :
    let η := fun z => (u.val (A.param i z)).val
    let N := (sphericalNormalFiber Γ (A.param i x)).starProjection
    let Q := fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x) (P.realizedCovariantAreaFirstJet i p.val x)
    P.normalHeightSourcePairing hk u i p.val x =
      Q (simonAreaDividedHeightSlot (η x)) + Q (simonAreaAngularGradientSlot (N.comp (fderiv ℝ η x))) := by
  intro η N Q
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  have hμ : μ ≠ 0 := (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'
  have hr : p.val.1 ^ l ≠ 0 := pow_ne_zero _ p.property.1.1.ne'
  let Z := P.shapeCoefficient hk (P.normalHeightShape u) i 0 (p.val,x)
  let w₁ := Q (simonAreaDividedHeightSlot (η x))
  let w₂ := Q (simonAreaAngularGradientSlot (N.comp (fderiv ℝ η x)))
  have h := P.shapeCoefficient_normalHeight_angularFlux hk i u hU hm p hb x hx
    (fullRankAt E hk p i hx) hd
  have hpair := simonAngularFluxComponent_pairing A i x Q (fderiv ℝ η x)
  have h' : p.val.1 * Z = p.val.1 ^ l * (μ * w₁ + μ * w₂) :=
    h.trans (congrArg (fun t => p.val.1 ^ l * (μ * w₁ + t)) hpair.symm)
  change p.val.1 / p.val.1 ^ l * (Z / μ) = w₁ + w₂
  field_simp [hr,hμ]
  linear_combination h'

theorem normalHeightValuePairing_eq_covector (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : (P.gauge p.val).2 ∈ U) (u : SmoothNormalSection A) (i : Fin A.count)
    {x : Vec l} (hx : x ∈ (A.param i).source)
    (hd : DifferentiableAt ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
      (P.realizedCovariantAreaFirstJet i p.val x)) :
    let Q := fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x) (P.realizedCovariantAreaFirstJet i p.val x)
    P.normalHeightValuePairing hk u i p.val x = Q (simonAreaDividedHeightSlot (u.val (A.param i x)).val) := by
  intro Q
  let w := u.val (A.param i x)
  let t := linkTranslationSection A hsphere w.val
  let η := fun z => (t.val (A.param i z)).val
  let N := (sphericalNormalFiber Γ (A.param i x)).starProjection
  have h := E.normalHeightSourcePairing_eq_covector hk p hU hm hb t i hx hd
  have hw : η x = w.val := Submodule.starProjection_eq_self_iff.mpr w.property
  have hN : N.comp (fderiv ℝ η x) = 0 :=
    normalDerivative_linkTranslationSection_eq_zero (hsphere := hsphere) i hx w
  exact h.trans (parallel_covector Q hw hN)

theorem normalHeightAngularPairing_eq_covector (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : (P.gauge p.val).2 ∈ U) (u : SmoothNormalSection A) (i : Fin A.count)
    {x : Vec l} (hx : x ∈ (A.param i).source)
    (hd : DifferentiableAt ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
      (P.realizedCovariantAreaFirstJet i p.val x)) :
    let η := fun z => (u.val (A.param i z)).val
    let N := (sphericalNormalFiber Γ (A.param i x)).starProjection
    let Q := fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x) (P.realizedCovariantAreaFirstJet i p.val x)
    P.normalHeightAngularPairing hk u i p.val x = Q (simonAreaAngularGradientSlot (N.comp (fderiv ℝ η x))) := by
  intro η N Q
  exact (congrArg₂ (· - ·) (E.normalHeightSourcePairing_eq_covector hk p hU hm hb u i hx hd)
    (E.normalHeightValuePairing_eq_covector hk p hU hm hb u i hx hd)).trans (add_sub_cancel_left _ _)

/-- Evaluation of the intrinsic value term in any chart representing the link point. -/
theorem intrinsicHeightValuePairing_param (E : P.EmbeddedRegularSlice D smallness distortion)
    (D' : AnnularChartCover A) (hk : k = l+1) (p : SimonAnnularCenter n τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U) (u : SmoothNormalSection A)
    {i : Fin A.count} {x : Vec l} (hx : x ∈ (A.param i).source) :
    P.intrinsicHeightValuePairing D' hk u p.val (A.param i x) = P.normalHeightValuePairing hk u i p.val x :=
  simonPrecompactAngularFunction_param_of_compatible D' (fun j => P.normalHeightValuePairing hk u j p.val)
    (fun _ _ _ _ ha hb' he => E.normalHeightValuePairing_eq_of_overlap hk p hU hm hb u ha hb' he) hx

/-- Evaluation of the intrinsic normal-connection pairing in any chart. -/
theorem intrinsicHeightAngularPairing_param (E : P.EmbeddedRegularSlice D smallness distortion)
    (D' : AnnularChartCover A) (hk : k = l+1) (p : SimonAnnularCenter n τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U) (u : SmoothNormalSection A)
    {i : Fin A.count} {x : Vec l} (hx : x ∈ (A.param i).source) :
    P.intrinsicHeightAngularPairing D' hk u p.val (A.param i x) = P.normalHeightAngularPairing hk u i p.val x :=
  simonPrecompactAngularFunction_param_of_compatible D' (fun j => P.normalHeightAngularPairing hk u j p.val)
    (fun _ _ _ _ ha hb' he => E.normalHeightAngularPairing_eq_of_overlap hk p hU hm hb u ha hb' he) hx

/-- Changing the finite cover preserves the intrinsic angular pairing as a
function on the entire link. -/
theorem intrinsicHeightAngularPairing_eq_of_cover (E : P.EmbeddedRegularSlice D smallness distortion)
    (D₁ D₂ : AnnularChartCover A) (hk : k = l+1) (p : SimonAnnularCenter n τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U) (u : SmoothNormalSection A) :
    P.intrinsicHeightAngularPairing D₁ hk u p.val = P.intrinsicHeightAngularPairing D₂ hk u p.val := by
  funext θ
  obtain ⟨i,hi⟩ := A.covers θ
  have hx := (A.param i).map_target hi
  have h := (E.intrinsicHeightAngularPairing_param D₁ hk p hU hm hb u hx).trans
    (E.intrinsicHeightAngularPairing_param D₂ hk p hU hm hb u hx).symm
  rwa [(A.param i).right_inv hi] at h

private theorem valuePairing_expansion (hk : k = l+1) (p : SimonAnnularCenter n τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v) (hb : (P.gauge p.val).2 ∈ U)
    (u : SmoothNormalSection A) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    P.normalHeightValuePairing hk u i p.val x = ∑ b, (u.val (A.param i x)).val b *
      P.normalHeightSourcePairing hk (linkTranslationSection A hsphere (EuclideanSpace.single b 1)) i p.val x := by
  let T := simonEuclideanChartCoords n hk
  let z := T.symm (p.val,x)
  let N := fun y => (sphericalNormalFiber Γ (A.param i y)).starProjection
  let B := fun y => (P.heightTransportChart hk i y).comp (N (T y).2)
  have hz : T z = (p.val,x) := T.apply_symm_apply _
  have hzΩ : z ∈ simonEuclideanChartSource A n τ hk i := by
    change T z ∈ (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param i).source
    rw [hz]
    exact ⟨p.property,hx⟩
  have hg : (P.gauge (T z).1).2 ∈ U := by rwa [hz]
  have hN : DifferentiableAt ℝ N (T z).2 := by
    rw [hz]
    exact (A.contDiffAt_sphericalNormalProjection hsphere hx 1).differentiableAt (by decide)
  have hNz : DifferentiableAt ℝ (fun y => N (T y).2) z :=
    hN.comp z (f := fun y => (T y).2) T.differentiableAt.snd
  have hB : DifferentiableAt ℝ B z := ((P.contDiffAt_heightTransportChart hk i hU hm hzΩ hg).differentiableAt
    (by simp)).clm_comp hNz
  let J := fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) z)
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  let L := (p.val.1 / p.val.1 ^ l / μ) • J.comp (fderiv ℝ B z).flip
  have hL (c : Vec d) :
      P.normalHeightSourcePairing hk (linkTranslationSection A hsphere c) i p.val x = L c := by
    have hD : fderiv ℝ (fun y => B y c) z = (fderiv ℝ B z).flip c := by
      ext ξ : 1
      exact congrArg (fun L : Vec (k+n) →L[ℝ] Vec (d+n) => L ξ)
        ((ContinuousLinearMap.apply ℝ (Vec (d+n)) c).fderiv_comp_left hB)
    change (p.val.1 / p.val.1^l) * (J (fderiv ℝ (fun y => B y c) z) / μ) =
      (p.val.1 / p.val.1^l / μ) * J ((fderiv ℝ B z).flip c)
    rw [hD]
    ring
  unfold normalHeightValuePairing
  simp_rw [hL]
  exact coordExpansion L _

omit [CompactSpace Γ] in
private theorem continuous_of_pullbacks (f : Γ → ℝ)
    (hf : ∀ i, ContinuousOn (fun x => f (A.param i x)) (A.param i).source) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  obtain ⟨i,hi⟩ := A.covers θ
  let e := A.param i
  have hc := (hf i).continuousAt (e.open_source.mem_nhds (e.map_target hi))
  apply (hc.comp (e.symm.continuousAt hi)).congr
  filter_upwards [e.open_target.mem_nhds hi] with y hy using congrArg f (e.right_inv hy)

private theorem continuousOn_sourcePairing (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U) (u : SmoothNormalSection A)
    (i : Fin A.count) : ContinuousOn (P.normalHeightSourcePairing hk u i p.val) (A.param i).source := by
  have h := (P.contDiffOn_shapeCoefficient E hk p (P.normalHeightShape u) i
    (P.contDiffOn_normalHeightShape hk hU hm hb u i) 0).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨p.property,hx⟩)
  exact continuousOn_const.mul (h.div (A.continuousOn_chartDensity i)
    (fun _ hx => (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'))

private theorem continuousOn_valuePairing (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U) (u : SmoothNormalSection A)
    (i : Fin A.count) : ContinuousOn (P.normalHeightValuePairing hk u i p.val) (A.param i).source := by
  apply ContinuousOn.congr _ (fun x hx => valuePairing_expansion hk p hU hm (hb p) u i hx)
  apply continuousOn_finsetSum
  intro b _
  exact ((EuclideanSpace.proj b : Vec d →L[ℝ] ℝ).continuous.comp_continuousOn
    (u.property i 0).continuousOn).mul (E.continuousOn_sourcePairing hk p hU hm hb _ i)

/-- Both split terms are continuous, so their signed integrals on the compact link exist. -/
theorem continuous_intrinsicHeightPairings (E : P.EmbeddedRegularSlice D smallness distortion)
    (D' : AnnularChartCover A) (hk : k = l+1) (p : SimonAnnularCenter n τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U) (u : SmoothNormalSection A) :
    Continuous (P.intrinsicHeightValuePairing D' hk u p.val) ∧
      Continuous (P.intrinsicHeightAngularPairing D' hk u p.val) := by
  constructor
  · apply continuous_of_pullbacks _ (A := A)
    intro i
    exact (E.continuousOn_valuePairing hk p hU hm hb u i).congr
      (fun _ hx => E.intrinsicHeightValuePairing_param D' hk p hU hm hb u hx)
  · apply continuous_of_pullbacks _ (A := A)
    intro i
    exact ((E.continuousOn_sourcePairing hk p hU hm hb u i).sub
      (E.continuousOn_valuePairing hk p hU hm hb u i)).congr
      (fun _ hx => E.intrinsicHeightAngularPairing_param D' hk p hU hm hb u hx)

/-- The source of the intrinsic high equation is the sum of the divided-height
and angular currents tested against the given normal section. -/
theorem intrinsicNormalHeightCoefficient_zero_eq_integral_value_add_angular
    (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U) (u : SmoothNormalSection A) :
    P.intrinsicNormalHeightCoefficient D hk u 0 p.val =
      (∫ θ, P.intrinsicHeightValuePairing D hk u p.val θ ∂A.riemannianVolume) +
      ∫ θ, P.intrinsicHeightAngularPairing D hk u p.val θ ∂A.riemannianVolume := by
  let _ := LinkAtlas.isFiniteMeasure_riemannianVolume A
  obtain ⟨hV,hW⟩ := E.continuous_intrinsicHeightPairings D hk p hU hm hb u
  rw [← integral_add (hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  let g := fun i x => deriv (P.normalHeightJetDensityPath hk i u 0 p.val x) 0
  have hg (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
      g i x = P.normalHeightSourcePairing hk u i p.val x := by
    have h := (P.hasDerivAt_normalHeightJetDensityPath hk i u hU hm p.property hx (hb p)
      (fullRankAt E hk p i hx) 0).deriv
    refine h.trans ?_
    change p.val.1 * _ / (p.val.1 ^ l * _) = p.val.1 / p.val.1 ^ l * (_ / _)
    ring
  have hcompat : ∀ i j x y, x ∈ (A.param i).source → y ∈ (A.param j).source →
      A.param i x = A.param j y → g i x = g j y :=
    fun i j x y hx hy he => (hg i x hx).trans ((E.normalHeightSourcePairing_eq_of_overlap
      hk p hU hm hb u hx hy he).trans (hg j y hy).symm)
  obtain ⟨i,hi⟩ := A.covers θ
  let x := (A.param i).symm θ
  have hx : x ∈ (A.param i).source := (A.param i).map_target hi
  have he : A.param i x = θ := (A.param i).right_inv hi
  change simonPrecompactAngularFunction D (fun j => g (D.index j)) θ =
    P.intrinsicHeightValuePairing D hk u p.val θ + P.intrinsicHeightAngularPairing D hk u p.val θ
  rw [← he,simonPrecompactAngularFunction_param_of_compatible D g hcompat hx,
    E.intrinsicHeightValuePairing_param D hk p hU hm hb u hx,
    E.intrinsicHeightAngularPairing_param D hk p hU hm hb u hx, hg i x hx]
  unfold normalHeightAngularPairing
  abel

end EmbeddedRegularSlice
end SimonPhysicalSlice
end
end Schauder.Analyticity
