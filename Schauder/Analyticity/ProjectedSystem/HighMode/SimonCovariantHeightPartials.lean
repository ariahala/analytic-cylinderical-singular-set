import Schauder.Analyticity.ProjectedSystem.HighMode.SimonCovariantHeightDensity

/-! # The two independent angular partials of the physical height source -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option maxHeartbeats 1000000 in
set_option cleanup.letToHave false in
/-- At fixed base jets and label, the height and its covariant angular jet enter
every frame column affinely. Thus the covariant density is analytic wherever
its value is positive. -/
theorem analyticAt_simonCovariantHeightJetDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (v : E → NormalSection Γ) (hk : k = l+1) (i : Fin A.count)
    (x : Vec l) (β : E) (a : Point n →L[ℝ] Vec d) (t : Point n →L[ℝ] E)
    (h : Point n →L[ℝ] Vec d) (q : Vec d) (ς : Vec l →L[ℝ] Vec d)
    (hpos : 0 < simonCovariantHeightJetDensity A v hk i x β a t q h ς) :
    AnalyticAt ℝ (fun y : Vec d × (Vec l →L[ℝ] Vec d) =>
      simonCovariantHeightJetDensity A v hk i x β a t y.1 h y.2) (q,ς) := by
  let pr := fun z => (sphericalNormalFiber Γ (A.param i z)).starProjection
  let frame := fun (y : Vec d × (Vec l →L[ℝ] Vec d)) =>
    simonSliceEuclideanJetFrame A v hk i x β a t y.1 h ((fderiv ℝ pr x).flip y.1 + y.2)
  change AnalyticAt ℝ (fun y => Real.sqrt (Matrix.gram ℝ (frame y)).det) (q,ς)
  change 0 < Real.sqrt (Matrix.gram ℝ (frame (q,ς))).det at hpos
  refine analyticAt_sqrt_gram_det (v := fun j y => frame y j) ?_ (Real.sqrt_pos.mp hpos)
  intro j
  let uξ := simonEuclideanChartCoords n hk (EuclideanSpace.single j 1)
  let Z := Vec d × (Vec l →L[ℝ] Vec d)
  let z : Z := (q,ς)
  have hq : AnalyticAt ℝ (fun y : Z => y.1) z := (ContinuousLinearMap.fst ℝ (Vec d) (Vec l →L[ℝ] Vec d)).analyticAt (q,ς)
  have hς : AnalyticAt ℝ (fun y : Z => y.2) z := (ContinuousLinearMap.snd ℝ (Vec d) (Vec l →L[ℝ] Vec d)).analyticAt (q,ς)
  let K := (fderiv ℝ pr x).flip
  have hW : AnalyticAt ℝ (fun y : Z => K y.1 + y.2) z := ((K.analyticAt _).comp hq).add hς
  have hw' : AnalyticAt ℝ (fun y : Z => (K y.1 + y.2) uξ.2) z :=
    ((ContinuousLinearMap.apply ℝ (Vec d) uξ.2).analyticAt _).comp hW
  let θ := A.param i x
  let L := linkPolarNormalTransportAt (v β) θ
  let DB := fderiv ℝ (fun b => linkPolarNormalTransportAt (v b) θ) β (t uξ.1)
  let DX := fderiv ℝ (fun z => linkPolarNormalTransportAt (v β) (A.param i z)) x uξ.2
  let c := a uξ.1 + uξ.1.1 • linkDirection (v β) θ +
    fderiv ℝ (fun b => linkDirection (v b) θ) β (t uξ.1)
  let g := fderiv ℝ (fun z => linkDirection (v β) (A.param i z)) x uξ.2
  have hB : AnalyticAt ℝ (fun y : Z => (c + DB y.1 + L (h uξ.1),uξ.1.2)) z :=
    ((analyticAt_const.add ((DB.analyticAt _).comp hq)).add analyticAt_const).prod analyticAt_const
  have hX : AnalyticAt ℝ (fun y : Z => (g + DX y.1 + L ((K y.1 + y.2) uξ.2), (0 : Vec n))) z :=
    ((analyticAt_const.add ((DX.analyticAt _).comp hq)).add ((L.analyticAt _).comp hw')).prod analyticAt_const
  change AnalyticAt ℝ (fun y : Z => (splitCoords d n).symm
    ((c + DB y.1 + L (h uξ.1),uξ.1.2) + (g + DX y.1 + L ((K y.1 + y.2) uξ.2),0))) z
  exact ((splitCoords d n).symm.toContinuousLinearMap.analyticAt _).comp (hB.add hX)

open private fderiv_prod_apply_eq_add_fixed from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalSliceTangentVectors
open private hasDerivAt_affineLine from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTripleVariationVelocity

private theorem hasDerivAt_jointSlotRay {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X × Y → ℝ) (q u : X) (ς w : Y)
    (he : DifferentiableAt ℝ e (q,ς)) :
    HasDerivAt (fun t : ℝ => e (q+t • u,ς+t • w))
      (fderiv ℝ (fun Q => e (Q,ς)) q u + fderiv ℝ (fun S => e (q,S)) ς w) 0 := by
  rw [← fderiv_prod_apply_eq_add_fixed he]
  exact he.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_affineLine q u).prodMk (hasDerivAt_affineLine ς w)) (by simp)

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

set_option maxHeartbeats 900000 in
set_option cleanup.letToHave false in
/-- The complementary angular source pairs the partial derivative in the
value jet with the test and the partial derivative in the normal angular
jet with its normal covariant derivative. Both are partials of the actual
relative area density at the realized independent jets. -/
theorem SimonPhysicalSlice.EmbeddedRegularSlice.hasDerivAt_normalHeightJetDensityPath_covariantPartials
    (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (i : Fin A.count) (u : SmoothNormalSection A)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (p : SimonAnnularCenter n τ) (hb : (P.gauge p.val).2 ∈ U)
    (x : Vec l) (hx : x ∈ (A.param i).source) :
    let η := fun y => (u.val (A.param i y)).val
    let Q := fun y => P.dividedHeight p.val (A.param i y)
    let N := (sphericalNormalFiber Γ (A.param i x)).starProjection
    let S := N.comp (fderiv ℝ Q x)
    let e := fun (a : Vec d) (w : Vec l →L[ℝ] Vec d) =>
      simonCovariantHeightJetDensity A v hk i x (P.gauge p.val).2
        (fderiv ℝ (fun y => (P.gauge y).1) p.val) (p.val.1 • fderiv ℝ (fun y => (P.gauge y).2) p.val)
        a (fderiv ℝ (fun y => P.height y (A.param i x)) p.val) w / Real.sqrt (linkChartMetric (A.param i) x).det
    HasDerivAt (P.normalHeightJetDensityPath hk i u 0 p.val x)
      (fderiv ℝ (fun a => e a S) (Q x) (η x) +
        fderiv ℝ (e (Q x)) S (N.comp (fderiv ℝ η x))) 0 := by
  intro η Q N S e
  let T := simonEuclideanChartCoords n hk
  let z := T.symm (p.val,x)
  have hT : simonEuclideanChartCoords n hk z = (p.val,x) := T.apply_symm_apply _
  have hz : z ∈ simonEuclideanChartSource A n τ hk i := by
    change simonEuclideanChartCoords n hk z ∈ (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param i).source
    rw [hT]
    exact ⟨p.property,hx⟩
  have hβ : (P.gauge (simonEuclideanChartCoords n hk z).1).2 ∈ U := by rwa [hT]
  let m := Real.sqrt (linkChartMetric (A.param i) x).det
  have hm : 0 < m := Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos
  let J := simonSliceEuclideanJetDensity A v hk i x (P.gauge p.val).2
    (fderiv ℝ (fun y => (P.gauge y).1) p.val) (p.val.1 • fderiv ℝ (fun y => (P.gauge y).2) p.val)
    (Q x) (fderiv ℝ (fun y => P.height y (A.param i x)) p.val) (fderiv ℝ Q x)
  have hj := P.regularChartJacobian_euclideanLinkChart_eq_jetDensity hk i hU hmodel hz hβ
  dsimp only at hj
  rw [hT] at hj
  change regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) z) = p.val.1^l * J at hj
  have hpos := regularChartJacobian_pos _ (P.euclideanLinkChart_smooth_fullRank hk i (E.smooth_immersion i) hz).2
  rw [hj] at hpos
  have hpJ : 0 < J := pos_of_mul_pos_right hpos (pow_nonneg p.property.1.1.le _)
  have hc := P.normalHeightJetDensityPath_zero_eq_covariant hk i u p x hx 0
  have hr := P.normalHeightJetDensityPath_zero_eq hk i u p.val x p.property.1.1.ne' hx 0
  have heq : e (Q x) S = J / m := by
    have hh := hc.symm.trans hr
    have hzero : (0:ℝ) • fderiv ℝ η x = 0 := by ext ξ : 1; simp only [smul_apply,zero_smul,zero_apply]
    simp only [zero_smul,add_zero] at hh
    change e (Q x) S = _ at hh
    dsimp only [η] at hzero
    rw [hzero,add_zero] at hh
    exact hh
  have hpe : 0 < e (Q x) S := heq ▸ div_pos hpJ hm
  let χ := fun (a : Vec d) (w : Vec l →L[ℝ] Vec d) =>
    simonCovariantHeightJetDensity A v hk i x (P.gauge p.val).2
      (fderiv ℝ (fun y => (P.gauge y).1) p.val) (p.val.1 • fderiv ℝ (fun y => (P.gauge y).2) p.val)
      a (fderiv ℝ (fun y => P.height y (A.param i x)) p.val) w
  have hpχ : 0 < χ (Q x) S := (div_pos_iff_of_pos_right hm).mp hpe
  have ha := analyticAt_simonCovariantHeightJetDensity A v hk i x (P.gauge p.val).2
    (fderiv ℝ (fun y => (P.gauge y).1) p.val) (p.val.1 • fderiv ℝ (fun y => (P.gauge y).2) p.val)
    (fderiv ℝ (fun y => P.height y (A.param i x)) p.val) (Q x) S hpχ
  let e' := fun y : Vec d × (Vec l →L[ℝ] Vec d) => e y.1 y.2
  have hχ : DifferentiableAt ℝ (fun y : Vec d × (Vec l →L[ℝ] Vec d) => χ y.1 y.2) (Q x,S) := ha.differentiableAt
  have hd : DifferentiableAt ℝ e' (Q x,S) := by
    change DifferentiableAt ℝ (fun y : Vec d × (Vec l →L[ℝ] Vec d) => χ y.1 y.2 / m) (Q x,S)
    simpa only [div_eq_mul_inv] using hχ.mul_const m⁻¹
  have he := hasDerivAt_jointSlotRay e' (Q x) (η x) S (N.comp (fderiv ℝ η x)) hd
  exact he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    P.normalHeightJetDensityPath_zero_eq_covariant hk i u p x hx t)

end
end Schauder.Analyticity
