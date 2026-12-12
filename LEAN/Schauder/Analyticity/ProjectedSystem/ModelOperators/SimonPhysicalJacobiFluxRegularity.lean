import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiFluxCoefficient
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactJacobiTest
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalBalanceJacobi

/-! # Smoothness of the off-shell physical source and flux coefficients -/

namespace Schauder.Analyticity

open Filter Set Metric MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff

noncomputable section

variable {n d k l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {K : Set (Point n)}

open private contDiffOn_labelPartial contDiffOn_angularPartial contDiffAt_gram_det_of_columns
  from Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaUniformTaylor
open private contDiffOn_chartDensity from Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients
open private fieldJet_affine from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiJetSlots

set_option cleanup.letToHave false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4000

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

private theorem contDiffAt_partialJet_apply
    {X J Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : X → J → ℝ) {x : X} {a : J} {z : Z}
    (hf : ContDiffAt ℝ ∞ (fun q : X × J => f q.1 q.2) (x,a))
    {v : Z → X × J} {w : Z → J} (hv : ContDiffAt ℝ ∞ v z) (hw : ContDiffAt ℝ ∞ w z) (he : v z = (x,a)) :
    ContDiffAt ℝ ∞ (fun t => fderiv ℝ (f (v t).1) (v t).2 (w t)) z := by
  rw [← he] at hf
  have h := (hf.fderiv_right (m := ∞) (by simp)).comp z hv
  apply (h.clm_apply ((contDiffAt_const (c := (0:X))).prodMk hw)).congr_of_eventuallyEq
  filter_upwards [hv.continuousAt.tendsto ((hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with t ht
  change ContDiffAt ℝ 1 (fun q : X × J => f q.1 q.2) (v t) at ht
  have hi : HasFDerivAt (fun j : J => ((v t).1,j)) (inr ℝ X J) (v t).2 := hasFDerivAt_prodMk_right _ _
  have hd : HasFDerivAt (fun q : X × J => f q.1 q.2)
      (fderiv ℝ (fun q : X × J => f q.1 q.2) (v t)) ((v t).1,(v t).2) :=
    (ht.differentiableAt one_ne_zero).hasFDerivAt
  have ht' := hd.comp (v t).2 hi
  exact congrArg (fun L : J →L[ℝ] ℝ => L (w t)) ht'.fderiv

private theorem contDiffAt_smul_normed {J Z : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {a : Z → ℝ} {v : Z → J} {z : Z}
    (ha : ContDiffAt ℝ ∞ a z) (hv : ContDiffAt ℝ ∞ v z) : ContDiffAt ℝ ∞ (fun y => a y • v y) z :=
  ha.smul hv

/-- In the unprojected angular slot the relative physical area is jointly smooth
in chart coordinates and jet variables at the zero model jet. -/
theorem HasSimonGaugeModelGeometry.contDiffAt_simonAreaFirstJetDensity_chart_zero
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k=l+1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    ContDiffAt ℝ ∞ (fun z : Vec l × SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l =>
      simonAreaFirstJetDensity A v hk i z.1 z.2) (x,0) := by
  let z₀ : Vec l × 𝒥 := (x,0)
  let φ (z : Vec l × 𝒥) := (z.2.1,z.1)
  have hφ : ContDiffAt ℝ ∞ φ z₀ := contDiffAt_snd.fst.prodMk contDiffAt_fst
  have hopen := hU.prod (A.param i).open_source
  have hn := hopen.mem_nhds (show φ z₀ ∈ U ×ˢ (A.param i).source from ⟨h₀,hx⟩)
  obtain ⟨_,_,_,_,hDir,hTr,_⟩ := hg
  have hθ := ((hDir i).contDiffAt hn).comp z₀ hφ
  have hP := ((hTr i).contDiffAt hn).comp z₀ hφ
  have hθB := ((contDiffOn_labelPartial hopen (hDir i)).contDiffAt hn).comp z₀ hφ
  have hθX := ((contDiffOn_angularPartial hopen (hDir i)).contDiffAt hn).comp z₀ hφ
  have hPB := ((contDiffOn_labelPartial hopen (hTr i)).contDiffAt hn).comp z₀ hφ
  have hPX := ((contDiffOn_angularPartial hopen (hTr i)).contDiffAt hn).comp z₀ hφ
  let frame (z : Vec l × 𝒥) := simonSliceEuclideanJetFrame A v hk i z.1 z.2.1 z.2.2.1
    z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
  have hframe (j : Fin (k+n)) : ContDiffAt ℝ ∞ (fun z => frame z j) z₀ := by
    let e := simonEuclideanChartCoords n hk (EuclideanSpace.single j 1)
    have ha : ContDiffAt ℝ ∞ (fun z : Vec l × 𝒥 => z.2.2.1 e.1) z₀ := by fun_prop
    have ht : ContDiffAt ℝ ∞ (fun z : Vec l × 𝒥 => z.2.2.2.1 e.1) z₀ := by fun_prop
    have hq : ContDiffAt ℝ ∞ (fun z : Vec l × 𝒥 => z.2.2.2.2.1) z₀ := by fun_prop
    have hh : ContDiffAt ℝ ∞ (fun z : Vec l × 𝒥 => z.2.2.2.2.2.1 e.1) z₀ := by fun_prop
    have hw : ContDiffAt ℝ ∞ (fun z : Vec l × 𝒥 => z.2.2.2.2.2.2 e.2) z₀ := by fun_prop
    have hbase := ((((ha.add (hθ.const_smul e.1.1)).add (hθB.clm_apply ht)).add
      ((hPB.clm_apply ht).clm_apply hq)).add (hP.clm_apply hh)).prodMk (contDiffAt_const (c := e.1.2))
    have hang := (((hθX.clm_apply (contDiffAt_const (c := e.2))).add
      ((hPX.clm_apply (contDiffAt_const (c := e.2))).clm_apply hq)).add
      (hP.clm_apply hw)).prodMk (contDiffAt_const (c := (0 : Vec n)))
    exact (splitCoords d n).symm.toContinuousLinearMap.contDiff.contDiffAt.comp z₀ (hbase.add hang)
  have hdet := contDiffAt_gram_det_of_columns hframe
  have hpos : 0 < (Matrix.gram ℝ (frame z₀)).det := det_gram_simonSliceEuclideanJetFrame_zero_pos hs v hv n hk i hx
  have hm := ((contDiffOn_chartDensity A i).contDiffAt ((A.param i).open_source.mem_nhds hx)).comp z₀
    (f := Prod.fst) contDiffAt_fst
  exact (hdet.sqrt hpos.ne').div hm (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'


private theorem contDiffAt_testFieldJet (u : SimonCompactJacobiTest A hs k K)
    (p : Point n) (i : Fin A.count) {x : Vec l} (hr : 0 < p.1) (hx : x ∈ (A.param i).source) :
    ContDiffAt ℝ ∞ (fun z : Point n × Vec l => simonPhysicalFieldJet A u.translation u.label u.field z.1 i z.2) (p,x) := by
  have hopen := (isOpen_univ (X := Point n)).prod (A.param i).open_source
  have hn := hopen.mem_nhds (show (p,x) ∈ univ ×ˢ (A.param i).source from ⟨mem_univ _,hx⟩)
  have hH := u.smoothHeight i
  have hDB := (contDiffOn_labelPartial hopen hH).contDiffAt hn
  have hDX := (contDiffOn_angularPartial hopen hH).contDiffAt hn
  have hrad : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => z.1.1) (p,x) := contDiffAt_fst.fst
  have hA := (u.smoothTranslation.contDiffAt.fderiv_right (m := ∞) (by simp)).comp (p,x)
    (f := Prod.fst) contDiffAt_fst
  have hB := (u.smoothLabel.contDiffAt.fderiv_right (m := ∞) (by simp)).comp (p,x)
    (f := Prod.fst) contDiffAt_fst
  exact (u.smoothLabel.contDiffAt.comp (p,x) (f := Prod.fst) contDiffAt_fst).prodMk (hA.prodMk
    ((contDiffAt_smul_normed hrad hB).prodMk (((hrad.inv hr.ne').smul (hH.contDiffAt hn)).prodMk
      (hDB.prodMk ((hrad.inv hr.ne').smul hDX)))))

private theorem zero_fieldJet (p : Point n) (i : Fin A.count) (x : Vec l) :
    simonPhysicalFieldJet A (0 : Point n → Vec d) (0 : Point n → linkDegreeOneSubspace A k) 0 p i x = 0 := by
  change ((0 : linkDegreeOneSubspace A k), fderiv ℝ (fun _ : Point n => (0 : Vec d)) p,
    p.1 • fderiv ℝ (fun _ : Point n => (0 : linkDegreeOneSubspace A k)) p, p.1⁻¹ • (0 : Vec d),
    fderiv ℝ (fun _ : Point n => (0 : Vec d)) p, p.1⁻¹ • fderiv ℝ (fun _ : Vec l => (0 : Vec d)) x) = 0
  have hz {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (r : ℝ) : r • (0 : X →L[ℝ] Y) = 0 := by
    ext ξ
    simp only [zero_apply,smul_zero]
  simp only [fderiv_fun_const,Pi.zero_apply,smul_zero,Prod.zero_eq_mk]
  rw [hz (X := Point n) (Y := linkDegreeOneSubspace A k) p.1, hz (X := Vec l) (Y := Vec d) p.1⁻¹]

private theorem scaled_testFieldJet (u : SimonCompactJacobiTest A hs k K)
    (p : Point n) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) (s : ℝ) :
    simonPhysicalFieldJet A (s • u.translation) (s • u.label) (s • u.field) p i x =
      s • simonPhysicalFieldJet A u.translation u.label u.field p i x := by
  have hH : DifferentiableAt ℝ (fun z : Point n × Vec l => u.field z.1 (A.param i z.2)) (p,x) :=
    ((u.smoothHeight i).contDiffAt ((isOpen_univ.prod (A.param i).open_source).mem_nhds ⟨mem_univ _,hx⟩)).differentiableAt (by simp)
  have h := fieldJet_affine (A := A) 0 u.translation 0 u.label 0 u.field p i x (differentiableAt_const (0 : Vec d))
    (u.smoothTranslation.differentiable (by simp) p) (differentiableAt_const (0 : linkDegreeOneSubspace A k)) (u.smoothLabel.differentiable (by simp) p)
    (differentiableAt_const (0:Vec d)) hH s
  simpa only [zero_add,zero_fieldJet] using h

private theorem contDiffAt_amplitudeJet (w : Vec d) (β : linkDegreeOneSubspace A k) (η : C(Γ,Vec d))
    (hη : ∀ i, ContDiffOn ℝ ∞ (fun x => η (A.param i x)) (A.param i).source)
    (c : Fin ((n+1)+1)) (p : Point n) (i : Fin A.count) {x : Vec l} (hr : 0 < p.1) (hx : x ∈ (A.param i).source) :
    ContDiffAt ℝ ∞ (fun z : Point n × Vec l => Fin.cases (motive := fun _ => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) (simonAmplitudeValueJet A β η z.1 i z.2)
      (fun j => simonAmplitudeGradientJet A w β η z.1 i z.2 (simonBaseCoordinate n j)) c) (p,x) := by
  have he := (hη i).contDiffAt ((A.param i).open_source.mem_nhds hx)
  have hval := he.comp (p,x) (f := Prod.snd) contDiffAt_snd
  have hd := (he.fderiv_right (m := ∞) (by simp)).comp (p,x) (f := Prod.snd) contDiffAt_snd
  have hrad : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => z.1.1) (p,x) := contDiffAt_fst.fst
  induction c using Fin.cases with
  | zero => exact contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk
      (((hrad.inv hr.ne').smul hval).prodMk (contDiffAt_const.prodMk ((hrad.inv hr.ne').smul hd)))))
  | succ j =>
    let L := simonBaseCoordinate n j
    have hη' := ((smulRightL ℝ (Point n) (Vec d) L).contDiff.contDiffAt).comp (p,x) hval
    exact contDiffAt_const.prodMk (contDiffAt_const.prodMk ((contDiffAt_smul_normed hrad contDiffAt_const).prodMk
      (contDiffAt_const.prodMk (hη'.prodMk contDiffAt_const))))

/-- The chart integrand itself is jointly smooth at the model, including all
spatial derivatives of the source and flux. -/
theorem HasSimonGaugeModelGeometry.contDiffAt_simonPhysicalAmplitudeChartCoefficient
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k=l+1) (u : SimonCompactJacobiTest A hs k K)
    (w : Vec d) (β : linkDegreeOneSubspace A k) (η : C(Γ,Vec d))
    (hη : ∀ i, ContDiffOn ℝ ∞ (fun x => η (A.param i x)) (A.param i).source)
    (c : Fin ((n+1)+1)) (p : Point n) (i : Fin A.count) {x : Vec l} (hr : 0 < p.1) (hx : x ∈ (A.param i).source) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Point n × Vec l => simonPhysicalAmplitudeChartCoefficient A v hk
      (z.1 • u.translation) (z.1 • u.label) (z.1 • u.field) w β η c i z.2.1 z.2.2) (0,p,x) := by
  let z₀ := ((0:ℝ),p,x)
  let S := ℝ × Point n × Vec l
  let J := fun z : Point n × Vec l => simonPhysicalFieldJet A u.translation u.label u.field z.1 i z.2
  have hj := (contDiffAt_testFieldJet u p i hr hx).comp z₀ (f := Prod.snd) contDiffAt_snd
  have harg : ContDiffAt ℝ ∞ (fun z : S => (z.2.2,z.1 • J z.2)) z₀ :=
    contDiffAt_snd.snd.prodMk (contDiffAt_smul_normed contDiffAt_fst hj)
  have hq := hg.contDiffAt_simonAreaFirstJetDensity_chart_zero hU h₀ hv hk i (n := n) hx
  have htest := (contDiffAt_amplitudeJet w β η hη c p i hr hx).comp z₀ (f := Prod.snd) contDiffAt_snd
  have hzJ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E) : (0:ℝ) • e = 0 := zero_smul ℝ e
  have hcov := contDiffAt_partialJet_apply (fun x j => simonAreaFirstJetDensity A v hk i x j) hq
    harg htest (congrArg (fun v : 𝒥 => (x,v)) (hzJ (J (p,x))))
  have hmass := ((contDiffOn_chartDensity A i).contDiffAt ((A.param i).open_source.mem_nhds hx)).comp z₀
    (f := fun z : S => z.2.2) contDiffAt_snd.snd
  have hrad : ContDiffAt ℝ ∞ (fun z : S => z.2.1.1) z₀ := contDiffAt_snd.fst.fst
  apply (((hrad.pow (k-1)).mul hmass).mul hcov).congr_of_eventuallyEq
  have hproj : ContinuousAt (fun z : S => z.2.2) z₀ := continuousAt_snd.snd
  filter_upwards [hproj ((A.param i).open_source.mem_nhds hx)] with z hz
  unfold simonPhysicalAmplitudeChartCoefficient
  rw [scaled_testFieldJet u _ _ hz]
  rfl


private theorem contDiffAt_integral_compactCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : AnnularChartCover A) (j : Fin D.count) (g : E × Vec l → ℝ) (q : E)
    (hg : ∀ x ∈ closedBall (D.center j) (D.radius j), ContDiffAt ℝ ∞ g (q,x)) :
    ContDiffAt ℝ ∞ (fun y => ∫ x in simonPrecompactAngularCell D j, g (y,x)) q := by
  apply contDiffAt_infty.mpr
  intro m
  let L := closedBall (D.center j) (D.radius j)
  have hc : IsCompact L := isCompact_closedBall _ _
  have hn : ∀ᶠ y in 𝓝 q, ∀ x ∈ L, ContDiffAt ℝ m g (y,x) :=
    hc.eventually_forall_of_forall_eventually fun x hx =>
      ((hg x hx).of_le (show (m:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  obtain ⟨O,⟨hO,hq⟩,hsub⟩ := (nhds_basis_opens q).mem_iff.mp hn
  have hcell := simonPrecompactAngularCell_subset_closedBall D j
  have hj : ContDiffOn ℝ m g (O ×ˢ L) := fun z hz => (hsub hz.1 z.2 hz.2).contDiffWithinAt
  apply ContDiffOn.contDiffAt _ (hq.mem_nhds hO)
  exact ContDiffOn.parametric_integral (μ := volume) (n := m) (f := fun y x => g (y,x)) hq hc hcell hj
    ((measure_mono hcell).trans_lt hc.measure_lt_top).ne

/-- Every finite derivative in time and the physical base can be taken through
the finite angular integrals at the positive model cylinder. -/
theorem HasSimonGaugeModelGeometry.contDiffAt_simonPhysicalAmplitudeCoefficient
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k=l+1) (D : AnnularChartCover A) (u : SimonCompactJacobiTest A hs k K)
    (w : Vec d) (β : linkDegreeOneSubspace A k) (η : C(Γ,Vec d))
    (hη : ∀ i, ContDiffOn ℝ ∞ (fun x => η (A.param i x)) (A.param i).source)
    (c : Fin ((n+1)+1)) (p : Point n) (hr : 0 < p.1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Point n => simonPhysicalAmplitudeCoefficient A D v hk
      (z.1 • u.translation) (z.1 • u.label) (z.1 • u.field) w β η c z.2) (0,p) := by
  apply ContDiffAt.sum
  intro j _
  let f (z : (ℝ × Point n) × Vec l) := simonPhysicalAmplitudeChartCoefficient A v hk
    (z.1.1 • u.translation) (z.1.1 • u.label) (z.1.1 • u.field) w β η c (D.index j) z.1.2 z.2
  apply contDiffAt_integral_compactCell D j f (0,p)
  intro x hx
  exact (hg.contDiffAt_simonPhysicalAmplitudeChartCoefficient hU h₀ hv hk u w β η hη c p (D.index j)
    hr (closedBall_subset_simonAngularSource D j hx)).comp ((0,p),x)
    (f := fun z : (ℝ × Point n) × Vec l => (z.1.1,z.1.2,z.2))
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))

/-- A single time neighborhood controls continuity of every coefficient on every
closed angular core over a compact positive base. -/
theorem HasSimonGaugeModelGeometry.eventually_continuousOn_simonPhysicalAmplitudeChartCoefficient
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k=l+1) (D : AnnularChartCover A) (u : SimonCompactJacobiTest A hs k K)
    (w : Vec d) (β : linkDegreeOneSubspace A k) (η : C(Γ,Vec d))
    (hη : ∀ i, ContDiffOn ℝ ∞ (fun x => η (A.param i x)) (A.param i).source)
    {B : Set (Point n)} (hB : IsCompact B) (hr : ∀ p ∈ B, 0 < p.1) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ (c : Fin ((n+1)+1)) (j : Fin D.count),
      ContinuousOn (fun z : Point n × Vec l => simonPhysicalAmplitudeChartCoefficient A v hk
        (s • u.translation) (s • u.label) (s • u.field) w β η c (D.index j) z.1 z.2)
        (B ×ˢ closedBall (D.center j) (D.radius j)) := by
  apply eventually_all.mpr
  intro c
  apply eventually_all.mpr
  intro j
  let L := B ×ˢ closedBall (D.center j) (D.radius j)
  let f (z : ℝ × Point n × Vec l) := simonPhysicalAmplitudeChartCoefficient A v hk
    (z.1 • u.translation) (z.1 • u.label) (z.1 • u.field) w β η c (D.index j) z.2.1 z.2.2
  have hL : IsCompact L := hB.prod (isCompact_closedBall _ _)
  have hn : ∀ᶠ s : ℝ in 𝓝 0, ∀ z ∈ L, ContDiffAt ℝ 1 f (s,z) := by
    apply hL.eventually_forall_of_forall_eventually
    intro z hz
    exact ((hg.contDiffAt_simonPhysicalAmplitudeChartCoefficient hU h₀ hv hk u w β η hη c z.1 (D.index j)
      (hr _ hz.1) (closedBall_subset_simonAngularSource D j hz.2)).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [hn] with s hs'
  intro z hz
  exact ((hs' z hz).continuousAt.comp (f := fun y : Point n × Vec l => (s,y))
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

/-- The physical trial stays in the family domain and retains positive chart
area simultaneously on all compact angular cores. -/
theorem HasSimonGaugeModelGeometry.eventually_regular_simonPhysicalAmplitudeTests
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k=l+1) (D : AnnularChartCover A) (u : SimonCompactJacobiTest A hs k K)
    {B : Set (Point n)} (hB : IsCompact B) (hr : ∀ p ∈ B, 0 < p.1) :
    ∀ᶠ s : ℝ in 𝓝 0, (∀ p ∈ B, s • u.label p ∈ U) ∧ ∀ (j : Fin D.count) (p : Point n), p ∈ B →
      ∀ x ∈ closedBall (D.center j) (D.radius j), 0 < simonPhysicalFieldArea A v
        (s • u.translation) (s • u.label) (s • u.field) p (D.index j) x := by
  have hlab : ∀ᶠ s : ℝ in 𝓝 0, ∀ p ∈ B, s • u.label p ∈ U := by
    apply hB.eventually_forall_of_forall_eventually
    intro p _
    exact (continuous_fst.smul (u.smoothLabel.continuous.comp continuous_snd)).continuousAt
      (hU.mem_nhds (show (0:ℝ) • u.label p ∈ U by rwa [zero_smul]))
  apply hlab.and
  apply eventually_all.mpr
  intro j
  let L := B ×ˢ closedBall (D.center j) (D.radius j)
  let i := D.index j
  let F (z : ℝ × Point n × Vec l) := simonPhysicalFieldArea A v (z.1 • u.translation)
    (z.1 • u.label) (z.1 • u.field) z.2.1 i z.2.2
  have hL : IsCompact L := hB.prod (isCompact_closedBall _ _)
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ∀ z ∈ L, 0 < F (s,z) := by
    apply hL.eventually_forall_of_forall_eventually
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    have hxs := closedBall_subset_simonAngularSource D j hx
    let Y := simonModelSliceDisplacement v u.translation u.label u.field
    have hY := hg.contDiffAt_compactTestDisplacement_chart hU _ _ u.field u.smoothTranslation u.smoothLabel
      u.smoothHeight i (p := p) (t := 0) (by rwa [zero_smul]) hxs
    have hzY (q : Point n) (θ : Γ) : Y 0 q θ = 0 := by
      simp [Y,simonModelSliceDisplacement,simonSlicePoint,hv,linkDirection,hs θ]
    have hf : ContinuousAt F (0,p,x) := (contDiffAt_simonModelDisplacedAreaDensity_family_zero
      hs Y hzY i (hr p hp) hxs (hY.of_le (by simp))).continuousAt
    have hzero : F (0,p,x) = 1 := by
      have hHt : (0:ℝ) • u.field = 0 := funext fun q => ContinuousMap.ext fun θ => zero_smul ℝ (u.field q θ)
      simp only [F,hHt,zero_smul]
      rw [hg.simonPhysicalFieldArea_eq_jetDensity hU hk 0 0 0 p i (hr p hp) hxs h₀
        (differentiableAt_const (0:Vec d)) (differentiableAt_const (0:linkDegreeOneSubspace A k)) (differentiableAt_const (0:Vec d))]
      rw [zero_fieldJet]
      exact simonAreaFirstJetDensity_zero hs v hv n hk i hxs
    exact hf (Ioi_mem_nhds (show 0 < F (0,p,x) by rw [hzero]; norm_num))
  filter_upwards [hnear] with s h p hp x hx using h (p,x) ⟨hp,hx⟩

end
end Schauder.Analyticity
