import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularAdjointJetRegularity
import Schauder.Analyticity.ProjectedSystem.Translation.SimonIntrinsicTranslationEquation
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaUniformTaylor
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceMoment

/-! # The physical translation current and its angularly integrated Taylor remainder -/

namespace Schauder.Analyticity
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section

open private existsUnique_integrationCell from Schauder.Analyticity.Foundations.ModelCone.LinkHausdorffArea
open private momentCoverAtlas from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments
open private contDiffOn_labelPartial contDiffOn_angularPartial from Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaUniformTaylor
open private realizedCovariantAreaFirstJet_angular_reconstruct from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightCovectorSlots
open private LinkAtlas.isFiniteMeasure_riemannianVolume LinkAtlas.measurableSet_image_integrationCell
  LinkAtlas.iUnion_image_integrationCell from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hs : ∀ θ : Γ, ‖θ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
  {P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q}
  {D : AnnularChartCover A} {smallness distortion : ℝ} {U : Set (linkDegreeOneSubspace A k)}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2500
set_option cleanup.letToHave false

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

omit [CompactSpace Γ] in
private theorem exists_precompactAngularCell_rep (D : AnnularChartCover A) (θ : Γ) :
    ∃ i x, x ∈ simonPrecompactAngularCell D i ∧ A.param (D.index i) x = θ := by
  obtain ⟨i,x,hx,he⟩ := (existsUnique_integrationCell (momentCoverAtlas D) θ).exists
  exact ⟨i,x,hx,he⟩

/-- The independent center-gradient variation of the physical density differentiates the
covariant area at the realized jet. The normal connection reconstruction leaves this slot fixed. -/
theorem SimonPhysicalSlice.EmbeddedRegularSlice.deriv_translationJetDensityPath_eq_covariantSlot
    (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1)
    (hU : IsOpen U) (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (p : SimonAnnularCenter n τ) (hb : (P.gauge p.val).2 ∈ U)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) (j : Fin (n+1)) (w : Vec d) :
    deriv (P.translationJetDensityPath hk i j p.val x w) 0 =
      fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x) (P.realizedCovariantAreaFirstJet i p.val x)
        ((0,(simonBaseCoordinate n j).smulRight w,0,0,0,0)) := by
  let J := P.realizedCovariantAreaFirstJet i p.val x
  let W : 𝒥 := (0,(simonBaseCoordinate n j).smulRight w,0,0,0,0)
  let F := simonCovariantAreaFirstJetDensity (n := n) A v hk i x
  have hd := (E.contDiffAt_covariantAreaDensity_realized hk hU hg p hb i hx).differentiableAt (by simp)
  have he : P.translationJetDensityPath hk i j p.val x w = fun t : ℝ => F (J+t • W) := by
    funext t
    let pr := fun y => (sphericalNormalFiber Γ (A.param i y)).starProjection
    let Q := fun y => P.dividedHeight p.val (A.param i y)
    let S := (pr x).comp (fderiv ℝ Q x)
    let β := (P.gauge p.val).2
    let a := fderiv ℝ (fun y => (P.gauge y).1) p.val
    let T := p.val.1 • fderiv ℝ (fun y => (P.gauge y).2) p.val
    let H := fderiv ℝ (fun y => P.height y (A.param i x)) p.val
    let L := (simonBaseCoordinate n j).smulRight w
    change simonSliceEuclideanJetDensity A v hk i x β (a+t • L) T (Q x) H (fderiv ℝ Q x) / _ =
      simonCovariantAreaFirstJetDensity A v hk i x (((β,a,T,Q x,H,S) : 𝒥) + t • (0,L,0,0,0,0))
    have hz {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
        t • (0 : X →L[ℝ] Y) = 0 := by ext y; simp
    have hRaw := realizedCovariantAreaFirstJet_angular_reconstruct P i p x hx
    change (fderiv ℝ pr x).flip (Q x) + S = fderiv ℝ Q x at hRaw
    simp only [Prod.mk_add_mk,Prod.smul_mk,hz,smul_zero,add_zero,
      simonCovariantAreaFirstJetDensity,simonCovariantHeightJetDensity]
    rw [hRaw]
  rw [he]
  exact (hasDerivAt_areaJet_ray hd W).deriv

/-- The intrinsic translation current is the link integral of the center-gradient slot
of the covariant area. This uses the physical jet including its angular dependence. -/
theorem SimonPhysicalSlice.EmbeddedRegularSlice.intrinsicTranslationCurrent_eq_covariantSlot
    (E : P.EmbeddedRegularSlice D smallness distortion) (D' : AnnularChartCover A) (hk : k = l+1)
    (hU : IsOpen U) (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (p : SimonAnnularCenter n τ) (hb : (P.gauge p.val).2 ∈ U) (j : Fin (n+1)) (w : Vec d) :
    P.intrinsicTranslationCurrent D' hk w j p.val =
      ∫ θ, simonPrecompactAngularFunction D' (fun i x =>
        fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D'.index i) x)
          (P.realizedCovariantAreaFirstJet (D'.index i) p.val x)
          ((0,(simonBaseCoordinate n j).smulRight w,0,0,0,0))) θ ∂A.riemannianVolume := by
  apply integral_congr_ae
  filter_upwards with θ
  obtain ⟨i,x,hx,rfl⟩ := exists_precompactAngularCell_rep D' θ
  rw [simonPrecompactAngularFunction_param D' _ hx,simonPrecompactAngularFunction_param D' _ hx]
  exact E.deriv_translationJetDensityPath_eq_covariantSlot hk hU hg p hb _ (closedBall_subset_simonAngularSource D' i
    (simonPrecompactAngularCell_subset_closedBall D' i hx)) j w

/-- Chartwise continuity on the compact partition gives integrability of the signed
link function, also when different chart formulas are used on adjacent cells. -/
theorem integrable_simonPrecompactAngularFunction (D : AnnularChartCover A)
    (g : Fin D.count → Vec l → ℝ)
    (hg : ∀ i, ContinuousOn (g i) (closedBall (D.center i) (D.radius i))) :
    Integrable (simonPrecompactAngularFunction D g) A.riemannianVolume := by
  let A' := momentCoverAtlas D
  let f := simonPrecompactAngularFunction D g
  let _ : IsFiniteMeasure A'.riemannianVolume := LinkAtlas.isFiniteMeasure_riemannianVolume A'
  rw [A.riemannianVolume_eq_for_other_atlas A', ← integrableOn_univ,
    ← LinkAtlas.iUnion_image_integrationCell A',integrableOn_finite_iUnion]
  intro i
  let e := A.param (D.index i)
  let K := closedBall (D.center i) (D.radius i)
  have hK : K ⊆ e.source := closedBall_subset_simonAngularSource D i
  have hKt : e '' K ⊆ e.target := image_subset_iff.mpr (fun _ hx => e.map_source (hK hx))
  have hec : IsCompact (e '' K) := (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn.mono hK)
  have hgc : ContinuousOn (fun θ => g i (e.symm θ)) (e '' K) :=
    (hg i).comp (e.symm.continuousOn.mono hKt) (by rintro _ ⟨x,hx,rfl⟩; rwa [e.left_inv (hK hx)])
  have hpart : A'.param i '' A'.integrationCell i ⊆ e '' K := image_mono (simonPrecompactAngularCell_subset_closedBall D i)
  refine ((hgc.integrableOn_compact hec).mono_set hpart).congr_fun ?_ (LinkAtlas.measurableSet_image_integrationCell A' i)
  rintro _ ⟨x,hx,rfl⟩
  change g i (e.symm (e x)) = f (A.param (D.index i) x)
  rw [e.left_inv (hK (simonPrecompactAngularCell_subset_closedBall D i hx))]
  exact (simonPrecompactAngularFunction_param D g hx).symm

private theorem contDiffAt_jetPartial {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y → Z} {q : X × Y} (h : ContDiffAt ℝ ∞ (fun z : X × Y => f z.1 z.2) q) :
    ContDiffAt ℝ ∞ (fun z : X × Y => fderiv ℝ (f z.1) z.2) q := by
  apply ((h.fderiv_right (m := ∞) (by simp)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ X Y))).congr_of_eventuallyEq
  filter_upwards [(h.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with z hz
  change ContDiffAt ℝ 1 (fun z : X × Y => f z.1 z.2) z at hz
  have hi : HasFDerivAt (fun y : Y => (z.1,y)) (ContinuousLinearMap.inr ℝ X Y) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hf : HasFDerivAt (fun t : X × Y => f t.1 t.2)
      (fderiv ℝ (fun t : X × Y => f t.1 t.2) z) (z.1,z.2) :=
    (hz.differentiableAt one_ne_zero).hasFDerivAt
  exact (hf.comp z.2 hi).fderiv

private theorem continuousAt_covectorAffine {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup J] [NormedSpace ℝ J] (e : X → J → ℝ) {x : X} {z : X → J} (w : J)
    (he : ContDiffAt ℝ ∞ (fun t : X × J => e t.1 t.2) (x,0)) (hz : ContinuousAt z x) :
    ContinuousAt (fun y =>
      (fderiv ℝ (e y) 0 + fderiv ℝ (fderiv ℝ (e y)) 0 (z y)) w) x := by
  let Q (x : X) := fderiv ℝ (e x)
  have hQ := contDiffAt_jetPartial (f := e) he
  have hDQ := contDiffAt_jetPartial (f := Q) hQ
  let i (y : X) := (y,(0 : J))
  have hi : ContinuousAt i x := continuousAt_id.prodMk continuousAt_const
  have hQ₀ : ContinuousAt (fun y => Q y 0) x := hQ.continuousAt.comp (f := i) hi
  have hL₀ : ContinuousAt (fun y => fderiv ℝ (Q y) 0) x := hDQ.continuousAt.comp (f := i) hi
  exact (hQ₀.add (hL₀.clm_apply hz)).clm_apply continuousAt_const

private theorem continuousAt_realizedCovariantJet (p : SimonAnnularCenter n τ)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    ContinuousAt (P.realizedCovariantAreaFirstJet i p.val) x := by
  let O := ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val
  have hO := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
  have hopen := hO.prod (A.param i).open_source
  have hz : (p.val,x) ∈ O ×ˢ (A.param i).source := ⟨simonBase_subset_iUnion_physicalAnnularBaseBall τ p.property,hx⟩
  have hinc : ContinuousAt (fun y : Vec l => (p.val,y)) x := continuousAt_const.prodMk continuousAt_id
  have hQ := ((P.dividedHeight_chart_smooth i).contDiffAt (hopen.mem_nhds hz)).continuousAt.comp hinc
  have hH := ((contDiffOn_labelPartial hopen (P.height_chart_smooth i)).contDiffAt (hopen.mem_nhds hz)).continuousAt.comp hinc
  have hX := ((contDiffOn_angularPartial hopen (P.dividedHeight_chart_smooth i)).contDiffAt (hopen.mem_nhds hz)).continuousAt.comp hinc
  have hN := (A.contDiffAt_sphericalNormalProjection hs hx 1).continuousAt
  exact continuousAt_const.prodMk (continuousAt_const.prodMk (continuousAt_const.prodMk
    (hQ.prodMk (hH.prodMk (hN.clm_comp hX)))))

/-- The affine model term in the physical covariant translation slot. -/
def simonTranslationCurrentAffineIntegrand {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : LinkAtlas l Γ) (v : V → NormalSection Γ) (hk : k = l+1)
    (i : Fin A.count) (x : Vec l) (z : SimonAreaFirstJet V n d l) (j : Fin (n+1)) (w : Vec d) : ℝ :=
  let Q := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
  (Q 0 + fderiv ℝ Q 0 z) ((0,(simonBaseCoordinate n j).smulRight w,0,0,0,0))

omit [CompactSpace Γ] in
set_option maxHeartbeats 1200000 in
private theorem continuousAt_affineTranslationIntegrand
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V → NormalSection Γ)
    (hk : k=l+1) (i : Fin A.count) (j : Fin (n+1)) (w : Vec d)
    (z : Vec l → SimonAreaFirstJet V n d l) {x : Vec l}
    (he : ContDiffAt ℝ ∞ (fun t : Vec l × SimonAreaFirstJet V n d l =>
      simonCovariantAreaFirstJetDensity A v hk i t.1 t.2) (x,0))
    (hz : ContinuousAt z x) :
    ContinuousAt (fun y =>
      let Q := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i y)
      (Q 0 + fderiv ℝ Q 0 (z y)) ((0,(simonBaseCoordinate n j).smulRight w,0,0,0,0))) x :=
  continuousAt_covectorAffine (X := Vec l) (J := SimonAreaFirstJet V n d l)
    (simonCovariantAreaFirstJetDensity A v hk i) (x := x) (z := z)
    ((0,(simonBaseCoordinate n j).smulRight w,0,0,0,0)) he hz

private theorem integrable_translationDensity (E : P.EmbeddedRegularSlice D smallness distortion)
    (D' : AnnularChartCover A) (hk : k = l+1) (hU : IsOpen U)
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (p : SimonAnnularCenter n τ)
    (hb : (P.gauge p.val).2 ∈ U) (j : Fin (n+1)) (w : Vec d) :
    Integrable (simonPrecompactAngularFunction D' (fun i x =>
      deriv (P.translationJetDensityPath hk (D'.index i) j p.val x w) 0)) A.riemannianVolume := by
  apply integrable_simonPrecompactAngularFunction
  intro i
  let b := D'.index i
  have hflux := (E.contDiffOn_translationCellFlux hk w b j).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨p.property,hx⟩)
  have hden := continuousOn_const (c := p.val.1 ^ l) |>.mul (A.continuousOn_chartDensity b)
  apply ((hflux.div hden (fun x hx => mul_ne_zero (pow_ne_zero _ p.property.1.1.ne')
    (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne')).congr ?_).mono (closedBall_subset_simonAngularSource D' i)
  intro x hx
  let T := simonEuclideanChartCoords n hk
  have hz : T.symm (p.val,x) ∈ simonEuclideanChartSource A n τ hk b := by
    change T (T.symm (p.val,x)) ∈ _ ×ˢ _
    rw [T.apply_symm_apply]
    exact ⟨p.property,hx⟩
  exact (P.hasDerivAt_translationJetDensityPath hk b j hU hg p.property hx hb
    (P.euclideanLinkChart_smooth_fullRank hk b (E.smooth_immersion b) hz).2 w).deriv

set_option maxHeartbeats 2000000 in
private theorem integrable_affineTranslationDensity (D' : AnnularChartCover A) (hk : k = l+1)
    (hU : IsOpen U) (hg : HasSimonGaugeModelGeometry A hs k n U v) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (p : SimonAnnularCenter n τ) (j : Fin (n+1)) (w : Vec d) :
    Integrable (simonPrecompactAngularFunction D' (fun i x =>
      simonTranslationCurrentAffineIntegrand A v hk (D'.index i) x
        (P.realizedCovariantAreaFirstJet (D'.index i) p.val x) j w)) A.riemannianVolume := by
  let Z := fun i => P.realizedCovariantAreaFirstJet (D'.index i) p.val
  obtain ⟨_,_,_,_,hDir,hTr,_⟩ := hg
  apply integrable_simonPrecompactAngularFunction
  intro i x hx
  have hx' := closedBall_subset_simonAngularSource D' i hx
  have he := contDiffAt_simonCovariantAreaFirstJetDensity (n := n) hs hU h₀ v hv hk (D'.index i) (hDir _) (hTr _) hx'
  have hz : ContinuousAt (Z i) x := continuousAt_realizedCovariantJet (P := P) p (D'.index i) hx'
  have hcont := continuousAt_affineTranslationIntegrand v hk (D'.index i) j w (Z i) (x := x) he hz
  exact hcont.continuousWithinAt

private theorem covector_sub_affine_apply {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (f a b : J →L[ℝ] ℝ) (w : J) : f w - (a+b) w = (f-a-b) w := by
  simp only [add_apply,sub_apply]
  abel

omit [CompactSpace Γ] in
private theorem integral_precompact_sub (D : AnnularChartCover A)
    (f g h : Fin D.count → Vec l → ℝ)
    (hf : Integrable (simonPrecompactAngularFunction D f) A.riemannianVolume)
    (hg : Integrable (simonPrecompactAngularFunction D g) A.riemannianVolume)
    (he : ∀ i x, x ∈ simonPrecompactAngularCell D i → f i x - g i x = h i x) :
    (∫ θ, simonPrecompactAngularFunction D f θ ∂A.riemannianVolume) -
      (∫ θ, simonPrecompactAngularFunction D g θ ∂A.riemannianVolume) =
      ∫ θ, simonPrecompactAngularFunction D h θ ∂A.riemannianVolume := by
  rw [← integral_sub hf hg]
  apply integral_congr_ae
  filter_upwards with θ
  obtain ⟨i,x,hx,rfl⟩ := exists_precompactAngularCell_rep D θ
  rw [simonPrecompactAngularFunction_param D _ hx,simonPrecompactAngularFunction_param D _ hx,
    simonPrecompactAngularFunction_param D _ hx]
  exact he i x hx

omit [CompactSpace Γ] in
set_option maxHeartbeats 1500000 in
private theorem translationDensity_sub_affine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V → NormalSection Γ) (hk : k=l+1) (i : Fin A.count) (x : Vec l)
    (z : SimonAreaFirstJet V n d l) (j : Fin (n+1)) (w : Vec d) (t : ℝ) :
    let Q := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
    let W : SimonAreaFirstJet V n d l := (0,(simonBaseCoordinate n j).smulRight w,0,0,0,0)
    t = Q z W → t - simonTranslationCurrentAffineIntegrand A v hk i x z j w =
      (Q z - Q 0 - fderiv ℝ Q 0 z) W := by
  intro Q W ht
  exact (congrArg (fun a : ℝ => a - (Q 0 + fderiv ℝ Q 0 z) W) ht).trans
    (covector_sub_affine_apply (Q z) (Q 0) (fderiv ℝ Q 0 z) W)

set_option maxHeartbeats 2000000 in
/-- In the realized jet, the physical translation current minus its integrated constant
and linear jet terms is the angular integral of the covector Taylor remainder. -/
theorem SimonPhysicalSlice.EmbeddedRegularSlice.intrinsicTranslationCurrent_sub_affine_eq_remainder
    (E : P.EmbeddedRegularSlice D smallness distortion) (D' : AnnularChartCover A) (hk : k = l+1)
    (hU : IsOpen U) (hg : HasSimonGaugeModelGeometry A hs k n U v) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (p : SimonAnnularCenter n τ) (hb : (P.gauge p.val).2 ∈ U) (j : Fin (n+1)) (w : Vec d) :
    let Z := fun i => P.realizedCovariantAreaFirstJet (D'.index i) p.val
    P.intrinsicTranslationCurrent D' hk w j p.val -
      (∫ θ, simonPrecompactAngularFunction D' (fun i x =>
        simonTranslationCurrentAffineIntegrand A v hk (D'.index i) x (Z i x) j w) θ ∂A.riemannianVolume) =
      simonTranslationTaylorMoment D' v hk j w Z := by
  intro Z
  apply integral_precompact_sub D' _ _ _
    (integrable_translationDensity E D' hk hU hg p hb j w)
    (integrable_affineTranslationDensity (P := P) D' hk hU hg h₀ hv p j w)
  intro i x hx
  exact translationDensity_sub_affine v hk (D'.index i) x (Z i x) j w _
    (E.deriv_translationJetDensityPath_eq_covariantSlot hk hU hg p hb (D'.index i)
      (closedBall_subset_simonAngularSource D' i (simonPrecompactAngularCell_subset_closedBall D' i hx)) j w)

end
end Schauder.Analyticity
