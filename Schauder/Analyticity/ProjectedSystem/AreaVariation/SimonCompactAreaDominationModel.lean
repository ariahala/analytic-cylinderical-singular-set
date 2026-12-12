import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactAreaDomination
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactAreaDominationSmooth
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactAreaTransition

/-! # Integrable majorants on the original model area cells -/

namespace Schauder.Analyticity

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section

open private uniform_timeJetNorm_on_link dominatedAreaVariation_of_timeJetNorm
  from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactAreaDomination

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option maxHeartbeats 1200000 in
/-- Smooth compactly supported displacements from the reference cone admit a
common time interval on all the original atlas cells. Their angular Hessian
densities are integrable on each cell at every base point. -/
theorem exists_dominated_simonModelAreaIncrement
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (D : ℝ → Point n → Γ → Vec d)
    (h₀ : ∀ p θ, D 0 p θ = 0) {K : Set (Point n)} (hK : IsCompact K)
    (hpos : ∀ p ∈ K, 0 < p.1) (hout : ∀ p ∉ K, ∀ t θ, D t p θ = 0)
    (hD : ∀ i p, p ∈ K → ∀ x ∈ (A.param i).source,
      ContDiffAt ℝ 3 (fun z : ℝ × Point n × Vec l => D z.1 z.2.1 (A.param i z.2.2)) (0,p,x))
    {Ω : Set (Vec n)} (hΩ : MeasurableSet Ω) :
    (∃ r : ℝ, 0 < r ∧ ∀ i, DominatedAreaVariation (simonModelAreaCellMeasure A Ω i)
      (simonModelAreaIncrement A k D i) (ball 0 r)) ∧
    ∀ p i, IntegrableOn (fun x => Real.sqrt (linkChartMetric (A.param i) x).det *
      simonModelDisplacedAreaHessian A D p i x) (A.integrationCell i) := by
  let C := annularChartCover A
  let V (i : Fin A.count) (z : ℝ × Point n × Vec l) := D z.1 z.2.1 (A.param i z.2.2)
  let G (i : Fin A.count) (z : ℝ × Point n × Vec l) := simonModelDisplacedAreaDensity A D z.2.1 i z.2.2 z.1
  let F (i : Fin A.count) (t : ℝ) (z : Point n × Vec l) := G i (t,z) - G i (0,z)
  let P i := fun w => ContDiffAt ℝ 3 (V i) w
  have hP (j : Fin C.count) (p : Point n) (hp : p ∈ K) (y : Vec l) (hy : y ∈ closedBall (C.center j) (C.radius j)) :
      ∀ᶠ w in 𝓝 (0,p,y), P (C.index j) w ∧ ContDiffAt ℝ 2 (F (C.index j)).uncurry w := by
    have hys := closedBall_subset_simonAngularSource C j hy
    have hV := hD (C.index j) p hp y hys
    have hG : ContDiffAt ℝ 2 (G (C.index j)) (0,p,y) :=
      contDiffAt_simonModelDisplacedAreaDensity_family_zero hs D h₀ (C.index j) (hpos _ hp) hys hV
    have hfixed := hG.comp (f := fun z : ℝ × Point n × Vec l => ((0:ℝ),z.2)) (0,p,y)
      (contDiffAt_const.prodMk contDiffAt_snd)
    exact (hV.eventually (by norm_num)).and ((hG.sub hfixed).eventually (by norm_num))
  have hmatch {i j : Fin A.count} {t : ℝ} {p : Point n} {x y : Vec l}
      (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source)
      (he : A.param i x = A.param j y) (hw : P j (t,p,y)) :
      (F i).uncurry =ᶠ[𝓝 (t,p,x)] fun z => F j z.1 (z.2.1,(A.param j).symm (A.param i z.2.2)) := by
    let e := A.param i
    let f := A.param j
    let H := fun z : ℝ × Point n × Vec l => (z.1,z.2.1,f.symm (e z.2.2))
    have ht : e x ∈ f.target := he ▸ f.map_source hy
    have hxy : f.symm (e x) = y := by rw [show e x = f y from he, f.left_inv hy]
    have hcx : Continuous (fun z : ℝ × Point n × Vec l => z.2.2) := continuous_snd.comp continuous_snd
    have hxcomp := ((f.symm.continuousAt ht).comp (e.continuousAt hx)).comp
      (f := fun z : ℝ × Point n × Vec l => z.2.2) (x := (t,p,x)) hcx.continuousAt
    have hc : ContinuousAt H (t,p,x) := continuousAt_fst.prodMk
      ((continuous_fst.comp continuous_snd).continuousAt.prodMk
        hxcomp)
    have hz : H (t,p,x) = (t,p,y) := by simp only [H,hxy]
    have hV := (show ContDiffAt ℝ 3 (V j) (H (t,p,x)) from hz ▸ hw).eventually (by norm_num)
    filter_upwards [hcx.continuousAt (e.open_source.mem_nhds hx),
      hcx.continuousAt (e.continuousAt hx (f.open_target.mem_nhds ht)),hc hV] with z hzs hzt hVz
    let u := f.symm (e z.2.2)
    have hy' : u ∈ f.source := f.map_target hzt
    have he' : e z.2.2 = f u := (f.right_inv hzt).symm
    change ContDiffAt ℝ 3 (V j) (z.1,z.2.1,u) at hVz
    have hv := hVz.comp (f := fun a : Vec l => (z.1,z.2.1,a)) u
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    have hc₀ : DifferentiableAt ℝ (fun a => D 0 z.2.1 (f a)) u := by
      simp only [h₀]; exact differentiableAt_const _
    exact congrArg₂ (· - ·)
      (simonModelDisplacedAreaDensity_eq_of_overlap A hs D _ _ hzs hy' he' (hv.differentiableAt (by norm_num)))
      (simonModelDisplacedAreaDensity_eq_of_overlap A hs D _ _ hzs hy' he' hc₀)
  obtain ⟨r,hr,B,hb⟩ := uniform_timeJetNorm_on_link C hK F P hP (fun hx hy he hw => hmatch hx hy he hw)
  have hzero (i : Fin A.count) (p : Point n) (hp : p ∉ K) (x : Vec l) (t : ℝ) : F i t (p,x) = 0 := by
    have hnear : D t =ᶠ[𝓝 p] D 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp] with q hq
      funext θ
      rw [hout q hq t θ,h₀]
    have hframe : simonHorizontalAccelerationFrame A (D t) p i x =
        simonHorizontalAccelerationFrame A (D 0) p i x := by
      funext j
      cases j with
      | inl j =>
        have h : (fun q => D t q (A.param i x)) =ᶠ[𝓝 p] (fun q => D 0 q (A.param i x)) :=
          hnear.mono (fun q hq => congrFun hq (A.param i x))
        simp only [simonHorizontalAccelerationFrame,Sum.elim_inl,dirDeriv,h.fderiv_eq]
      | inr j => simp only [simonHorizontalAccelerationFrame,Sum.elim_inr,hnear.eq_of_nhds]
    simp [F,G,simonModelDisplacedAreaDensity,hframe]
  have hall (i : Fin A.count) := dominatedAreaVariation_of_timeJetNorm hK i k hΩ (F i) hr (hb i) (hzero i)
  refine ⟨⟨r,hr,fun i => (hall i).1⟩,?_⟩
  intro p i
  simpa only [F,G,simonModelDisplacedAreaHessian,deriv_sub_const_fun] using (hall i).2 p

variable {hs : ∀ θ : Γ, ‖θ.val‖ = 1}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {U : Set ↥(linkDegreeOneSubspace A k)}

set_option maxHeartbeats 1200000 in
/-- The joint smoothness required by the Gram calculation follows from the
gauge geometry and three derivatives of the translation, label and chart height. -/
theorem HasSimonGaugeModelGeometry.contDiffAt_modelSliceDisplacement_zero
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (i : Fin A.count) {p : Point n} {x : Vec l} (hx : x ∈ (A.param i).source)
    (ha : ContDiffAt ℝ 3 a p) (hb : ContDiffAt ℝ 3 b p)
    (hH : ContDiffAt ℝ 3 (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x)) :
    ContDiffAt ℝ 3 (fun z : ℝ × Point n × Vec l => simonModelSliceDisplacement v a b H
      z.1 z.2.1 (A.param i z.2.2)) (0,p,x) := by
  let Z := ℝ × Point n × Vec l
  let q : Z := (0,p,x)
  have ht : ContDiffAt ℝ 3 (fun z : Z => z.1) q := contDiffAt_fst
  have hp : ContDiffAt ℝ 3 (fun z : Z => z.2.1) q := contDiffAt_fst.comp q contDiffAt_snd
  have hx' : ContDiffAt ℝ 3 (fun z : Z => z.2.2) q := contDiffAt_snd.comp q contDiffAt_snd
  have hm := (ht.smul (hb.comp q hp)).prodMk hx'
  have hz : ((0:ℝ) • b p,x) ∈ U ×ˢ (A.param i).source := ⟨by simpa only [zero_smul] using h₀,hx⟩
  obtain ⟨_,_,_,_,hθ,hP,_⟩ := hg
  have hN := (hU.prod (A.param i).open_source).mem_nhds hz
  have hθ := ((hθ i).contDiffAt hN).of_le (m := 3) (by norm_num)
  have hP := ((hP i).contDiffAt hN).of_le (m := 3) (by norm_num)
  have hθ' := hθ.comp q hm
  have hP' := hP.comp q hm
  have hr := hp.fst
  have hchart := (A.smooth_param i 3).contDiffAt ((A.param i).open_source.mem_nhds hx)
  have he := hchart.comp q (f := fun z : Z => z.2.2) hx'
  have hheight := hH.comp q (f := fun z : Z => z.2) contDiffAt_snd
  have htranslation := ht.smul (ha.comp q hp)
  have hdisp := ((htranslation.add (hr.smul hθ')).add (hP'.clm_apply (ht.smul hheight))).sub (hr.smul he)
  exact hdisp

/-- Original-cell domination and angular integrability of the finite-cylinder
three-mode area for compactly supported physical tests. -/
theorem HasSimonGaugeModelGeometry.dominated_modelSliceArea_onCylinder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (R : ℝ) {K : Set (Point n)} (hK : IsCompact K) (hpos : ∀ p ∈ K, 0 < p.1)
    (hKa : tsupport a ⊆ K) (hKb : tsupport b ⊆ K) (hKH : tsupport H ⊆ K)
    (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b)
    (hH : ∀ i p, p ∈ K → ∀ x ∈ (A.param i).source,
      ContDiffAt ℝ 3 (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x)) :
    let D := simonModelSliceDisplacement v a b H
    (∃ r : ℝ, 0 < r ∧ ∀ i, DominatedAreaVariation (simonModelAreaCellMeasure A (ball 0 R) i)
      (simonModelAreaIncrement A k D i) (ball 0 r)) ∧
    ∀ p i, IntegrableOn (fun x => Real.sqrt (linkChartMetric (A.param i) x).det *
      simonModelDisplacedAreaHessian A D p i x) (A.integrationCell i) := by
  intro D
  apply exists_dominated_simonModelAreaIncrement hs k D _ hK hpos _ _ isOpen_ball.measurableSet
  · intro p θ
    simp [D,simonModelSliceDisplacement,simonSlicePoint,hv,linkDirection,hs θ]
  · intro p hp t θ
    have ha := image_eq_zero_of_notMem_tsupport (fun hz => hp (hKa hz))
    have hb := image_eq_zero_of_notMem_tsupport (fun hz => hp (hKb hz))
    have hh := image_eq_zero_of_notMem_tsupport (fun hz => hp (hKH hz))
    simp [D,simonModelSliceDisplacement,simonSlicePoint,ha,hb,hh,hv,linkDirection,hs θ]
  · intro i p hp x hx
    exact hg.contDiffAt_modelSliceDisplacement_zero hU h₀ a b H i hx ha.contDiffAt hb.contDiffAt (hH i p hp x hx)

end
end Schauder.Analyticity
