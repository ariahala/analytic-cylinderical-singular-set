import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiFluxRegularity
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceEquation
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceCurrent

/-! # The value and base-divergence terms of the high Euler balance -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

noncomputable section

set_option cleanup.letToHave false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4000

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)}

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

open private contDiffOn_labelPartial contDiffOn_angularPartial contDiffAt_gram_det_of_columns
  from Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaUniformTaylor
open private contDiffAt_jetPartial from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceCurrent
open private contDiffAt_smul_normed from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiFluxRegularity
open private contDiffOn_chartDensity
  from Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients

/-- At every regular jet, the physical first-jet density is jointly smooth in
the angular chart coordinate and in all of its independent jet slots. -/
theorem HasSimonGaugeModelGeometry.contDiffAt_simonAreaFirstJetDensity_chart_of_pos
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (J : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) (hb : J.1 ∈ U)
    (hpos : 0 < simonAreaFirstJetDensity A v hk i x J) :
    ContDiffAt ℝ ∞ (fun z : Vec l × 𝒥 => simonAreaFirstJetDensity A v hk i z.1 z.2) (x,J) := by
  let z₀ : Vec l × 𝒥 := (x,J)
  let φ (z : Vec l × 𝒥) := (z.2.1,z.1)
  have hφ : ContDiffAt ℝ ∞ φ z₀ := contDiffAt_snd.fst.prodMk contDiffAt_fst
  have hopen := hU.prod (A.param i).open_source
  have hn := hopen.mem_nhds (show φ z₀ ∈ U ×ˢ (A.param i).source from ⟨hb,hx⟩)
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
  have hreg : (Matrix.gram ℝ (frame z₀)).det ≠ 0 := by
    intro hz
    change 0 < Real.sqrt (Matrix.gram ℝ (frame z₀)).det / _ at hpos
    rw [hz, Real.sqrt_zero, zero_div] at hpos
    exact (lt_irrefl _ hpos)
  have hm := ((contDiffOn_chartDensity A i).contDiffAt ((A.param i).open_source.mem_nhds hx)).comp z₀
    (f := Prod.fst) contDiffAt_fst
  exact (hdet.sqrt hreg).div hm (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'

private theorem contDiffAt_rightSliceDerivative
    {E F X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E × F → Y} {g : X → E × F} {p : X}
    (hf : ContDiffAt ℝ ∞ f (g p)) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun y => f ((g z).1,y)) (g z).2) p := by
  exact (contDiffAt_jetPartial (f := fun x y => f (x,y)) hf).comp p hg

private theorem contDiffAt_simonPhysicalFieldJet_of_smooth
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (i : Fin A.count) (x : Vec l)
    (hp : 0 < p.1) (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (hH : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x)) :
    ContDiffAt ℝ ∞ (fun z : Point n × Vec l => simonPhysicalFieldJet A a b H z.1 i z.2) (p,x) := by
  let g (z : Point n × Vec l) := H z.1 (A.param i z.2)
  let swap (z : Point n × Vec l) := (z.2,z.1)
  have hswap : ContDiffAt ℝ ∞ swap (p,x) := contDiffAt_snd.prodMk contDiffAt_fst
  have hgswap : ContDiffAt ℝ ∞ (fun z : Vec l × Point n => g (z.2,z.1)) (swap (p,x)) :=
    hH.comp (x,p) (f := fun z : Vec l × Point n => (z.2,z.1)) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hg : ContDiffAt ℝ ∞ g (p,x) := hH
  have hDb : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => fderiv ℝ (fun y => g (y,z.2)) z.1) (p,x) :=
    contDiffAt_rightSliceDerivative hgswap hswap
  have hDx : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => fderiv ℝ (fun y => g (z.1,y)) z.2) (p,x) :=
    contDiffAt_rightSliceDerivative hg contDiffAt_id
  have hrad : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => z.1.1) (p,x) := contDiffAt_fst.fst
  have hA := (ha.fderiv_right (m := ∞) (by simp)).comp (p,x) (f := Prod.fst) contDiffAt_fst
  have hB := (hb.fderiv_right (m := ∞) (by simp)).comp (p,x) (f := Prod.fst) contDiffAt_fst
  exact (hb.comp (p,x) (f := Prod.fst) contDiffAt_fst).prodMk (hA.prodMk
    ((contDiffAt_smul_normed hrad hB).prodMk (((hrad.inv hp.ne').smul hg).prodMk
      (hDb.prodMk ((hrad.inv hp.ne').smul hDx)))))

set_option backward.isDefEq.respectTransparency false in
/-- The area covector of a smooth trial varies smoothly in the base and the
angular coordinate at all positive-radius regular chart points. -/
theorem HasSimonGaugeModelGeometry.contDiffAt_simonPhysicalCovector_of_smooth
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (i : Fin A.count) {x : Vec l}
    (hp : 0 < p.1) (hx : x ∈ (A.param i).source) (hbU : b p ∈ U)
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (hH : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hpos : 0 < simonAreaFirstJetDensity A v hk i x (simonPhysicalFieldJet A a b H p i x)) :
    ContDiffAt ℝ ∞ (fun z : Point n × Vec l => (fderiv ℝ
      (simonAreaFirstJetDensity A v hk i z.2) (simonPhysicalFieldJet A a b H z.1 i z.2) :
        𝒥 →L[ℝ] ℝ)) (p,x) := by
  let F (z : Vec l × 𝒥) := simonAreaFirstJetDensity A v hk i z.1 z.2
  let G (z : Point n × Vec l) := (z.2, simonPhysicalFieldJet A a b H z.1 i z.2)
  have hF : ContDiffAt ℝ ∞ F (G (p,x)) :=
    hg.contDiffAt_simonAreaFirstJetDensity_chart_of_pos hU hk i hx _ hbU hpos
  have hG : ContDiffAt ℝ ∞ G (p,x) := contDiffAt_snd.prodMk
    (contDiffAt_simonPhysicalFieldJet_of_smooth a b H p i x hp ha hb hH)
  exact contDiffAt_rightSliceDerivative hF hG

/-- The weighted value coefficient in the high test, with its angular
derivative slot set to zero. -/
def simonPhysicalHeightValueCLM (A : LinkAtlas l Γ)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (i : Fin A.count) (p : Point n) (x : Vec l) : Vec d →L[ℝ] ℝ :=
  (p.1 ^ (k - 1) * Real.sqrt (linkChartMetric (A.param i) x).det) •
    ((simonAreaCovectorSlotL simonAreaDividedHeightSlot
      (fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (simonPhysicalFieldJet A a b H p i x))).comp
      (p.1⁻¹ • ContinuousLinearMap.id ℝ (Vec d)))

theorem simonPhysicalHeightValueCLM_apply (A : LinkAtlas l Γ)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (i : Fin A.count) (p : Point n) (x : Vec l) (e : Vec d) :
    simonPhysicalHeightValueCLM A v hk a b H i p x e =
      (p.1 ^ (k - 1) * Real.sqrt (linkChartMetric (A.param i) x).det) *
        fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (simonPhysicalFieldJet A a b H p i x)
          (0,0,0,p.1⁻¹ • e,0,0) := by
  rfl

private def heightFluxCLM (A : LinkAtlas l Γ)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (j : Fin (n+1)) (i : Fin A.count) (p : Point n) (x : Vec l) : Vec d →L[ℝ] ℝ :=
  (p.1 ^ (k - 1) * Real.sqrt (linkChartMetric (A.param i) x).det) •
    ((simonAreaCovectorSlotL simonAreaBaseHeightGradientSlot
      (fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (simonPhysicalFieldJet A a b H p i x))).comp
      (smulRightL ℝ (Point n) (Vec d) (simonBaseCoordinate n j)))

private theorem heightFluxCLM_eval (A : LinkAtlas l Γ)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (η : C(Γ,Vec d)) (j : Fin (n+1)) (i : Fin A.count) (p : Point n) (x : Vec l) :
    simonPhysicalAmplitudeChartCoefficient A v hk a b H 0 0 η j.succ i p x =
      heightFluxCLM A v hk a b H j i p x (η (A.param i x)) := by
  simp only [simonPhysicalAmplitudeChartCoefficient, Fin.cases_succ, simonAmplitudeGradientJet,
    smulRight_zero, smul_zero]
  rfl

private theorem contDiffAt_integralBaseCLM
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : AnnularChartCover A) (i : Fin D.count)
    (G : E × Vec l → F →L[ℝ] ℝ) (u : Vec l → F) (p : E) (e : E)
    (hG : ∀ x ∈ closedBall (D.center i) (D.radius i), ContDiffAt ℝ ∞ G (p,x))
    (hu : ∀ x ∈ closedBall (D.center i) (D.radius i), ContDiffAt ℝ ∞ u x) :
    DifferentiableAt ℝ (fun q => ∫ x in simonPrecompactAngularCell D i, G (q,x) (u x)) p ∧
      fderiv ℝ (fun q => ∫ x in simonPrecompactAngularCell D i, G (q,x) (u x)) p e =
        ∫ x in simonPrecompactAngularCell D i, fderiv ℝ G (p,x) (e,0) (u x) := by
  let K := closedBall (D.center i) (D.radius i)
  let C := simonPrecompactAngularCell D i
  let g (z : E × Vec l) := G z (u z.2)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hCK : C ⊆ K := simonPrecompactAngularCell_subset_closedBall D i
  have hgc (x) (hx : x ∈ K) : ContDiffAt ℝ 1 g (p,x) := by
    have hg := (hG x hx).clm_apply ((hu x hx).comp (p,x) (f := Prod.snd) contDiffAt_snd)
    exact hg.of_le (by simp)
  have hn : ∀ᶠ q in 𝓝 p, ∀ x ∈ K, ContDiffAt ℝ 1 g (q,x) :=
    hc.eventually_forall_of_forall_eventually fun x hx => (hgc x hx).eventually (by simp)
  obtain ⟨O, ⟨hp, hO⟩, hsub⟩ := (nhds_basis_opens p).mem_iff.mp hn
  have hInt := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume)
    (f := fun q x => g (q,x)) (hO.mem_nhds hp) hc
    ((measure_mono hCK).trans_lt hc.measure_lt_top).ne hCK
    (fun z hz => (show ContDiffAt ℝ 1 g (z.1,z.2) from (hsub hz.1) z.2 hz.2).contDiffWithinAt)
  let F (x : Vec l) := fderiv ℝ (fun q => g (q,x)) p
  let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  have hFr : IntegrableOn F C := by
    let R : ((E × Vec l) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      (compL ℝ E (E × Vec l) ℝ).flip (inl ℝ E (Vec l))
    have hcont : ContinuousOn (fun x => R (fderiv ℝ g (p,x))) K := by
      intro x hx
      exact (R.continuous.continuousAt.comp
        (((hgc x hx).continuousAt_fderiv (by simp)).comp
          (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
    have hEq (x) (hx : x ∈ K) : F x = R (fderiv ℝ g (p,x)) := by
      have hD : HasFDerivAt g (fderiv ℝ g (p,x)) (p,x) :=
        ((hgc x hx).differentiableAt one_ne_zero).hasFDerivAt
      have hpair : HasFDerivAt (fun q : E => (q,x)) (inl ℝ E (Vec l)) p :=
        hasFDerivAt_prodMk_left p x
      exact (hD.comp p hpair).fderiv
    exact ((hcont.congr hEq).integrableOn_compact hc).mono_set hCK
  refine ⟨hInt.differentiableAt, ?_⟩
  change fderiv ℝ (fun q => ∫ x in C, g (q,x)) p e = _
  rw [hInt.fderiv]
  change ev (∫ x in C, F x) = _
  rw [← ev.integral_comp_comm hFr]
  refine setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i) ?_
  intro x hx
  have hDG : HasFDerivAt G (fderiv ℝ G (p,x)) (p,x) :=
    ((hG x (hCK hx)).differentiableAt (by simp)).hasFDerivAt
  have hpair : HasFDerivAt (fun q : E => (q,x)) (inl ℝ E (Vec l)) p :=
    hasFDerivAt_prodMk_left p x
  have hD := hDG.comp p hpair
  exact congrArg (fun L : E →L[ℝ] ℝ => L e)
    ((ContinuousLinearMap.apply ℝ ℝ (u x)).hasFDerivAt.comp p hD).fderiv

set_option backward.isDefEq.respectTransparency false in
/-- After taking the base divergence, every term involving the value of the
angular test is a continuous chart covector evaluated on that test. -/
theorem HasSimonGaugeModelGeometry.exists_highEulerBaseValueCellFunctional
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (D : AnnularChartCover A) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n)
    (hp : 0 < p.1) (hbU : b p ∈ U) (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (hH : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      ContDiffAt ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param (D.index i) z.2)) (p,x))
    (hpos : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      0 < simonAreaFirstJetDensity A v hk (D.index i) x (simonPhysicalFieldJet A a b H p (D.index i) x)) :
    ∃ L : Fin D.count → Vec l → (Vec d →L[ℝ] ℝ),
      (∀ i, ContinuousOn (L i) (closedBall (D.center i) (D.radius i))) ∧
      ∀ η : SmoothNormalSection A,
        (∑ j : Fin (n+1), dirDeriv (coordDir n j) (simonPhysicalAmplitudeCoefficient A D v hk a b H
          0 0 (simonJacobiFixedField A η) j.succ) p) -
        (∑ i, ∫ x in simonPrecompactAngularCell D i,
          simonPhysicalHeightValueCLM A v hk a b H (D.index i) p x ((η.val (A.param (D.index i) x)).val)) =
        ∑ i, ∫ x in simonPrecompactAngularCell D i, L i x ((η.val (A.param (D.index i) x)).val) := by
  let P := Point n × Vec l
  let F (j : Fin (n+1)) (i : Fin D.count) (z : P) := heightFluxCLM A v hk a b H j (D.index i) z.1 z.2
  let V (i : Fin D.count) (z : P) := simonPhysicalHeightValueCLM A v hk a b H (D.index i) z.1 z.2
  let Q (i : Fin D.count) (z : P) : 𝒥 →L[ℝ] ℝ := fderiv ℝ (simonAreaFirstJetDensity A v hk (D.index i) z.2)
    (simonPhysicalFieldJet A a b H z.1 (D.index i) z.2)
  let R (i : Fin D.count) (z : P) := z.1.1 ^ (k - 1) * Real.sqrt (linkChartMetric (A.param (D.index i)) z.2).det
  have hQ i x (hx : x ∈ closedBall (D.center i) (D.radius i)) : ContDiffAt ℝ ∞ (Q i) (p,x) :=
    hg.contDiffAt_simonPhysicalCovector_of_smooth hU hk a b H p (D.index i) hp
      (closedBall_subset_simonAngularSource D i hx) hbU ha hb (hH i x hx) (hpos i x hx)
  have hR i x (hx : x ∈ closedBall (D.center i) (D.radius i)) : ContDiffAt ℝ ∞ (R i) (p,x) := by
    have hr : ContDiffAt ℝ ∞ (fun z : P => z.1.1) (p,x) := contDiffAt_fst.fst
    exact (hr.pow _).mul (((contDiffOn_chartDensity A (D.index i)).contDiffAt
      ((A.param (D.index i)).open_source.mem_nhds (closedBall_subset_simonAngularSource D i hx))).comp
        (p,x) (f := fun z : P => z.2) contDiffAt_snd)
  have hF j i x (hx : x ∈ closedBall (D.center i) (D.radius i)) : ContDiffAt ℝ ∞ (F j i) (p,x) := by
    let slot : Vec d →L[ℝ] 𝒥 := simonAreaBaseHeightGradientSlot.toContinuousLinearMap.comp
      (smulRightL ℝ (Point n) (Vec d) (simonBaseCoordinate n j))
    have hslot : ContDiffAt ℝ ∞ (fun _ : P => slot) (p,x) := contDiffAt_const
    have hcomp : ContDiffAt ℝ ∞ (fun z : P => (Q i z).comp slot) (p,x) :=
      (hQ i x hx).clm_comp hslot
    exact (hR i x hx).smul hcomp
  have hV i x (hx : x ∈ closedBall (D.center i) (D.radius i)) : ContDiffAt ℝ ∞ (V i) (p,x) := by
    have hr : ContDiffAt ℝ ∞ (fun z : P => z.1.1) (p,x) := contDiffAt_fst.fst
    have hI : ContDiffAt ℝ ∞ (fun z : P => z.1.1⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) (p,x) :=
      (hr.inv hp.ne').smul contDiffAt_const
    let L : (𝒥 →L[ℝ] ℝ) →L[ℝ] (Vec d →L[ℝ] ℝ) :=
      simonAreaCovectorSlotL (X := 𝒥) simonAreaDividedHeightSlot
    have hq := L.contDiff.contDiffAt.comp (p,x) (hQ i x hx)
    have hcomp := ((compL ℝ (Vec d) (Vec d) ℝ).contDiff.contDiffAt.comp (p,x) hq).clm_apply hI
    exact (hR i x hx).smul hcomp
  let L (i : Fin D.count) (x : Vec l) :=
    (∑ j : Fin (n+1), fderiv ℝ (F j i) (p,x) (coordDir n j,0)) - V i (p,x)
  have hL i : ContinuousOn (L i) (closedBall (D.center i) (D.radius i)) := by
    refine (continuousOn_finsetSum _ (fun j _ => ?_)).sub ?_
    · intro x hx
      have hinc : ContinuousAt (fun y : Vec l => (p,y)) x := continuousAt_const.prodMk continuousAt_id
      exact ((((hF j i x hx).continuousAt_fderiv (by simp)).comp hinc).clm_apply
        continuousAt_const).continuousWithinAt
    · intro x hx
      have hinc : ContinuousAt (fun y : Vec l => (p,y)) x := continuousAt_const.prodMk continuousAt_id
      exact ((hV i x hx).continuousAt.comp hinc).continuousWithinAt
  refine ⟨L, hL, ?_⟩
  intro η
  let Uη (i : Fin D.count) (x : Vec l) := (η.val (A.param (D.index i) x)).val
  let C (i : Fin D.count) := simonPrecompactAngularCell D i
  have hη i x (hx : x ∈ closedBall (D.center i) (D.radius i)) :
      ContDiffAt ℝ ∞ (Uη i) x :=
    (contDiffOn_infty.mpr (η.property (D.index i))).contDiffAt
      ((A.param (D.index i)).open_source.mem_nhds (closedBall_subset_simonAngularSource D i hx))
  have hd j : dirDeriv (coordDir n j) (simonPhysicalAmplitudeCoefficient A D v hk a b H
      0 0 (simonJacobiFixedField A η) j.succ) p =
      ∑ i, ∫ x in C i, fderiv ℝ (F j i) (p,x) (coordDir n j,0) (Uη i x) := by
    have he : simonPhysicalAmplitudeCoefficient A D v hk a b H 0 0
        (simonJacobiFixedField A η) j.succ =
        fun q => ∑ i, ∫ x in C i, F j i (q,x) (Uη i x) := by
      funext q
      simp only [simonPhysicalAmplitudeCoefficient, heightFluxCLM_eval]
      rfl
    have hcell := fun i => contDiffAt_integralBaseCLM D i (F j i) (Uη i) p
      (coordDir n j) (hF j i) (hη i)
    rw [he, dirDeriv, fderiv_fun_sum (fun i _ => (hcell i).1), sum_apply]
    exact Finset.sum_congr rfl fun i _ => (hcell i).2
  simp_rw [hd]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hinc (x : Vec l) : ContinuousAt (fun y : Vec l => (p,y)) x :=
    continuousAt_const.prodMk continuousAt_id
  have hi j : IntegrableOn (fun x => fderiv ℝ (F j i) (p,x) (coordDir n j,0) (Uη i x)) (C i) :=
    ((show ContinuousOn (fun x => fderiv ℝ (F j i) (p,x) (coordDir n j,0) (Uη i x))
      (closedBall (D.center i) (D.radius i)) from fun x hx =>
        ((((hF j i x hx).continuousAt_fderiv (by simp)).comp (hinc x)).clm_apply
          continuousAt_const |>.clm_apply (hη i x hx).continuousAt).continuousWithinAt).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set (simonPrecompactAngularCell_subset_closedBall D i)
  have hv : IntegrableOn (fun x => V i (p,x) (Uη i x)) (C i) :=
    ((show ContinuousOn (fun x => V i (p,x) (Uη i x)) (closedBall (D.center i) (D.radius i))
      from fun x hx => (((hV i x hx).continuousAt.comp (hinc x)).clm_apply
        (hη i x hx).continuousAt).continuousWithinAt).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set (simonPrecompactAngularCell_subset_closedBall D i)
  rw [← integral_finsetSum _ (fun j _ => hi j), ← integral_sub]
  · apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i)
    intro x _
    simp only [L, V, Uη, sub_apply, sum_apply]
  · exact integrable_finsetSum _ fun j _ => hi j
  · exact hv

end
end Schauder.Analyticity
