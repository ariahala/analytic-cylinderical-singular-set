import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeEndpointFields
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionEndpoints

/-! # Physical endpoint fields and their fixed-angle trial and base derivatives -/

namespace Schauder.Analyticity

open Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private noncomputable def gaugeTrialInclusionL :
    UnitAnnulusGaugeParameters B d n →L[ℝ] UnitAnnulusSliceParameters B l d n :=
  let tail := snd ℝ (Vec d) (B × ℝ × Vec n)
  (fst ℝ (Vec d) (B × ℝ × Vec n)).prod
    ((((fst ℝ B (ℝ × Vec n)).comp tail).prod (0 : UnitAnnulusGaugeParameters B d n →L[ℝ] Vec l)).prod
      ((snd ℝ B (ℝ × Vec n)).comp tail))

private theorem norm_gaugeTrialInclusionL :
    ‖gaugeTrialInclusionL (B := B) (l := l) (d := d) (n := n)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x.1,(x.2.1,(0 : Vec l)),x.2.2)‖ ≤ 1 * ‖x‖
  simp only [one_mul,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _), le_refl]

private def gaugeTrialInsert (q : Vec l) (x : UnitAnnulusGaugeParameters B d n) :
    UnitAnnulusSliceParameters B l d n := (x.1,(x.2.1,q),x.2.2)

private theorem gaugeTrialInsert_eq (q : Vec l) (x : UnitAnnulusGaugeParameters B d n) :
    gaugeTrialInsert q x = ((0,(0,q),0,0) : UnitAnnulusSliceParameters B l d n) + gaugeTrialInclusionL x := by
  simp [gaugeTrialInsert, gaugeTrialInclusionL]

private theorem affine_restriction_jet
    {P E Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : P →L[ℝ] E) (f : E → Y) (v : E) (x : P) (j : ℕ) (hf : ContDiffAt ℝ ∞ f (v + L x)) :
    iteratedFDeriv ℝ j (fun p => f (v + L p)) x =
      (iteratedFDeriv ℝ j f (v + L x)).compContinuousLinearMap (fun _ => L) := by
  let g := fun e => f (v + e)
  have h : ContDiffAt ℝ j g (L x) :=
    (hf.comp (L x) (contDiffAt_const.add contDiffAt_id)).of_le (by simp)
  rw [show (fun p => f (v + L p)) = g ∘ L from rfl, iteratedFDeriv_comp_linear_at L g x j h]
  simp only [g, iteratedFDeriv_comp_add_left]

/-- Local chart restriction with a continuous transverse parameter: all base jets
vary continuously in both parameters, even though the transverse chart need only be continuous. -/
private theorem continuousAt_restricted_jets
    {P E Y Ω : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace Ω] (L : P →L[ℝ] E) {v : Ω → E} {φ : E → Y} {f : P → Ω → Y}
    {x : P} {θ : Ω} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ φ U)
    (hv : ContinuousAt v θ) (hmem : v θ + L x ∈ U)
    (heq : ∀ᶠ w : P × Ω in 𝓝 (x,θ), f w.1 w.2 = φ (v w.2 + L w.1)) :
    ContDiffAt ℝ ∞ (fun p => f p θ) x ∧ ∀ j : ℕ,
      ContinuousAt (fun w : P × Ω => iteratedFDeriv ℝ j (fun p => f p w.2) w.1) (x,θ) ∧
      iteratedFDeriv ℝ j (fun p => f p θ) x =
        (iteratedFDeriv ℝ j φ (v θ + L x)).compContinuousLinearMap (fun _ => L) := by
  let eval (w : P × Ω) := v w.2 + L w.1
  have hEval : ContinuousAt eval (x,θ) :=
    (hv.comp continuousAt_snd).add (L.continuous.continuousAt.comp continuousAt_fst)
  have hAt := (hf _ hmem).contDiffAt (hU.mem_nhds hmem)
  have hEq' : (fun p => f p θ) =ᶠ[𝓝 x] (fun p => φ (v θ + L p)) :=
    (continuousAt_id.prodMk continuousAt_const : ContinuousAt (fun p : P => (p,θ)) x).preimage_mem_nhds heq
  refine ⟨(hAt.comp x (contDiffAt_const.add L.contDiff.contDiffAt)).congr_of_eventuallyEq hEq', fun j => ?_⟩
  let J := fun w : P × Ω => (iteratedFDeriv ℝ j φ (eval w)).compContinuousLinearMap (fun _ => L)
  have hJ : ContinuousAt J (x,θ) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL (F := Y) (fun _ : Fin j => L)).continuous.continuousAt.comp
      ((hAt.continuousAt_iteratedFDeriv (k := j) (by simp)).comp_of_eq hEval rfl)
  have hLocal : (fun w : P × Ω => iteratedFDeriv ℝ j (fun p => f p w.2) w.1) =ᶠ[𝓝 (x,θ)] J := by
    filter_upwards [eventually_eventually_nhds.mpr heq, hEval.eventually_mem (hU.mem_nhds hmem)] with w hw hwU
    have hE : (fun p => f p w.2) =ᶠ[𝓝 w.1] (fun p => φ (v w.2 + L p)) :=
      (continuousAt_id.prodMk continuousAt_const :
        ContinuousAt (fun p : P => (p,w.2)) w.1).preimage_mem_nhds hw
    exact ((hE.iteratedFDeriv ℝ j).eq_of_nhds).trans
      (affine_restriction_jet L φ (v w.2) w.1 j ((hf _ hwU).contDiffAt (hU.mem_nhds hwU)))
  exact ⟨hJ.congr_of_eventuallyEq hLocal, hLocal.eq_of_nhds⟩

private theorem restricted_difference_jets
    {P E Y Ω : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace Ω] (L : P →L[ℝ] E) (hL : ‖L‖ ≤ 1) {v : Ω → E} {φ : ℝ → E → Y}
    {f : ℝ → P → Ω → Y} {x : P} {θ : Ω} {V : Set E} {M : ℕ → ℝ}
    (hV : IsOpen V) (hv : ContinuousAt v θ) (hxV : v θ + L x ∈ V)
    (h₀ : ContDiffOn ℝ ∞ (φ 0) V ∧ ∀ᶠ w : P × Ω in 𝓝 (x,θ), f 0 w.1 w.2 = φ 0 (v w.2+L w.1))
    (h₁ : ContDiffOn ℝ ∞ (φ 1) V ∧ ∀ᶠ w : P × Ω in 𝓝 (x,θ), f 1 w.1 w.2 = φ 1 (v w.2+L w.1))
    (hj : ∀ j, ‖iteratedFDeriv ℝ j (fun e => φ 1 e - φ 0 e) (v θ + L x)‖ ≤ M j) :
      let F := fun (p : P) (angle : Ω) => f 1 p angle - f 0 p angle
      ContDiffAt ℝ ∞ (fun p => F p θ) x ∧ ∀ j : ℕ,
        ContinuousAt (fun w : P × Ω => iteratedFDeriv ℝ j (fun p => F p w.2) w.1) (x,θ) ∧
        ‖iteratedFDeriv ℝ j (fun p => F p θ) x‖ ≤ M j := by
    have heq : ∀ᶠ w : P × Ω in 𝓝 (x,θ),
        f 1 w.1 w.2 - f 0 w.1 w.2 = φ 1 (v w.2 + L w.1) - φ 0 (v w.2 + L w.1) :=
      h₁.2.and h₀.2 |>.mono (fun _ h => congrArg₂ (· - ·) h.1 h.2)
    have h := continuousAt_restricted_jets (f := fun p θ => f 1 p θ - f 0 p θ)
      (φ := fun e => φ 1 e - φ 0 e) L hV (h₁.1.sub h₀.1) hv hxV heq
    refine ⟨h.1,fun j => ⟨(h.2 j).1,?_⟩⟩
    rw [(h.2 j).2]
    apply le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    apply le_trans _ (hj j)
    apply mul_le_of_le_one_right (norm_nonneg _)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (pow_le_one₀ (norm_nonneg L) (hL) (n := j))

private theorem exists_trial_chart
    {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H)
    (x : UnitAnnulusGaugeParameters B d n) (θ : Γ)
    (hr : x.2.2.1 ∈ Icc (1/2) 2) (hy : x.2.2.2 ∈ closedBall 0 1)
    (hu : ‖x.1‖ < D.threshold) (hb : ‖x.2.1‖ < D.threshold) :
    ∃ j c, ∃ (hc : c ∈ D.centers j) (q : Vec l),
      q ∈ (A.param (C.index j)).source ∧ A.param (C.index j) q = θ ∧
      gaugeTrialInsert q x ∈ ball (unitAnnulusSliceModelParameters B (d := d) c.val) (D.chart j c hc).radius := by
  obtain ⟨j,q,hq,hθ⟩ := exists_unitAnnulusClosedChartCore_preimage C θ hr hy
  obtain ⟨c,hc,hcov⟩ := D.covers j _ hq
  exact ⟨j,c,hc,q,(unitAnnulusClosedChartCore_pos_source C j (by norm_num) hq).2,hθ,
    hcov x.1 x.2.1 hu hb⟩


private theorem eventually_affine_chart_domain
    {P E Ω : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Ω]
    (L : P →L[ℝ] E) {v : Ω → E} {V : Set E} {S : Set P} {W : Set Ω}
    {x : P} {θ : Ω} (hv : ContinuousAt v θ) (hV : IsOpen V) (hS : IsOpen S) (hW : IsOpen W)
    (hxV : v θ + L x ∈ V) (hxS : x ∈ S) (hθ : θ ∈ W) :
    ∀ᶠ w : P × Ω in 𝓝 (x,θ), v w.2 + L w.1 ∈ V ∧ w.1 ∈ S ∧ w.2 ∈ W := by
  have hfst : ContinuousAt (Prod.fst : P × Ω → P) (x,θ) := continuousAt_fst
  have hsnd : ContinuousAt (Prod.snd : P × Ω → Ω) (x,θ) := continuousAt_snd
  have hEval : ContinuousAt (fun w : P × Ω => v w.2 + L w.1) (x,θ) :=
    (hv.comp hsnd).add (L.continuous.continuousAt.comp hfst)
  exact (hEval.eventually_mem (hV.mem_nhds hxV)).and
    ((hfst.eventually_mem (hS.mem_nhds hxS)).and (hsnd.eventually_mem (hW.mem_nhds hθ)))

section
variable {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
variable {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
variable {D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H}
variable {z : ℝ → Vec d → B → UnitAnnulusPhysicalBase Γ n → UnitAnnulusPhysicalRoot Γ} {a : ℝ}
private def gaugeChartRepresentatives (D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H)
    (z : ℝ → Vec d → B → UnitAnnulusPhysicalBase Γ n → UnitAnnulusPhysicalRoot Γ) (a : ℝ) : Prop :=
      ∀ j c (hc : c ∈ D.centers j),
        let i := C.index j
        let E := UnitAnnulusSliceParameters B l d n
        let X := UnitAnnulusSliceUnknowns A i c.val.2.1
        let V := ball (unitAnnulusSliceModelParameters B (d := d) c.val) (D.chart j c hc).radius
        ∃ g : ℝ × E → X, ContDiffOn ℝ ∞ g (Ioo (-1 : ℝ) 2 ×ˢ V) ∧
          (∀ t ∈ Ioo (-1 : ℝ) 2, ∀ e ∈ V, unitAnnulusTrialBase A i e ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 →
            ‖e.1‖ < D.threshold → ‖e.2.1.1‖ < D.threshold →
            unitAnnulusDecodeIntersectionRoot A i c.val.2.1 e.2.1.2 (g (t,e)) =
              z t e.1 e.2.1.1 (unitAnnulusTrialBase A i e)) ∧
          ∀ m γ, 0 ≤ γ → γ ≤ 1 → HorizontalHolderBound V
            (fun e => unitAnnulusTrialDisplacement A i c.val.2.1 e (g (1,e)) -
              unitAnnulusTrialDisplacement A i c.val.2.1 e (g (0,e))) m γ (D.bound m*a)


variable (hcharts : gaugeChartRepresentatives D z a)
local notation "gP" => UnitAnnulusGaugeParameters B d n
local notation "gE" => UnitAnnulusSliceParameters B l d n
local notation "gL" => (gaugeTrialInclusionL (B := B) (d := d) (l := l) (n := n))
local notation "gS" => (unitAnnulusGaugeInterior (B := B) (d := d) (n := n) D.threshold)
local notation "gField" => (unitAnnulusRootNormalAt z)

set_option cleanup.letToHave false in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 80000 in
include hcharts in
private theorem gauge_closed_value (x : gP) (θ : Γ) (hr : x.2.2.1 ∈ Icc (1/2) 2) (hy : x.2.2.2 ∈ closedBall 0 1)
    (hu : ‖x.1‖ < D.threshold) (hb : ‖x.2.1‖ < D.threshold) :
    ‖gField 1 x θ - gField 0 x θ‖ ≤ D.bound 0 * a := by
  have ht₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have ht₁ : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  obtain ⟨j,c,hc,q,_,hθ,he⟩ := exists_trial_chart D x θ hr hy hu hb
  obtain ⟨g,_,hEq,hH⟩ := hcharts j c hc
  let e := gaugeTrialInsert q x
  have hBase : unitAnnulusTrialBase A (C.index j) e = (x.2.2.1,θ,x.2.2.2) :=
    Prod.ext rfl (Prod.ext hθ rfl)
  have hcore : unitAnnulusTrialBase A (C.index j) e ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 :=
    hBase.symm ▸ ⟨hr,mem_univ _,hy⟩
  have hpt (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
      unitAnnulusTrialDisplacement A (C.index j) c.val.2.1 e (g (t,e)) = gField t x θ := by
    have h := congrArg (fun v : UnitAnnulusPhysicalRoot Γ => v.2.2) (hEq t ht e he hcore hu hb)
    rw [hBase] at h
    simpa only [unitAnnulusTrialDisplacement,unitAnnulusRootNormalAt,e,gaugeTrialInsert] using h
  have hbound := (hH 0 0 le_rfl zero_le_one).1 0 le_rfl e he
  rw [norm_iteratedFDeriv_zero] at hbound
  exact hpt 1 ht₁ ▸ hpt 0 ht₀ ▸ hbound

set_option cleanup.letToHave false in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 80000 in
include hcharts in
private theorem gauge_closed_angular_continuity (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) (x : gP)
    (hr : x.2.2.1 ∈ Icc (1/2) 2) (hy : x.2.2.2 ∈ closedBall 0 1)
    (hu : ‖x.1‖ < D.threshold) (hb : ‖x.2.1‖ < D.threshold) : Continuous (gField t x) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  obtain ⟨j,c,hc,q,hq,hθ,he⟩ := exists_trial_chart D x θ hr hy hu hb
  let i := C.index j
  let V := ball (unitAnnulusSliceModelParameters B (d := d) c.val) (D.chart j c hc).radius
  let inv := (A.param i).symm
  let e (angle : Γ) := gaugeTrialInsert (inv angle) x
  have hTarget : θ ∈ (A.param i).target := hθ ▸ (A.param i).map_source hq
  have hInv : inv θ = q := hθ ▸ (A.param i).left_inv hq
  have hEV : e θ ∈ V := by change gaugeTrialInsert (inv θ) x ∈ V; rwa [hInv]
  have hE : ContinuousAt e θ := continuousAt_const.prodMk
    ((continuousAt_const.prodMk ((A.param i).continuousAt_symm hTarget)).prodMk continuousAt_const)
  obtain ⟨g,hg,hEq,_⟩ := hcharts j c hc
  have hg' : ContDiffOn ℝ ∞ (fun e => g (t,e)) V :=
    hg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => ⟨ht,h⟩)
  have hν : ContDiff ℝ ∞ (fun z : UnitAnnulusSliceUnknowns A i c.val.2.1 => z.2.2.val) :=
    (Submodule.subtypeL (sphericalNormalFiber Γ (A.param i c.val.2.1))).contDiff.comp contDiff_snd.snd
  have hsm : ContDiffOn ℝ ∞ (fun p => unitAnnulusTrialDisplacement A i c.val.2.1 p (g (t,p))) V :=
    (D.chart j c hc).normalSmooth.clm_apply (hν.comp_contDiffOn hg')
  apply ((hsm.contDiffAt (isOpen_ball.mem_nhds hEV)).continuousAt.comp hE).congr_of_eventuallyEq
  filter_upwards [hE.eventually_mem (isOpen_ball.mem_nhds hEV),
    (A.param i).open_target.mem_nhds hTarget] with angle hangleV hangleT
  have hBase : unitAnnulusTrialBase A i (e angle) = (x.2.2.1,angle,x.2.2.2) :=
    Prod.ext rfl (Prod.ext ((A.param i).right_inv hangleT) rfl)
  have hCore : unitAnnulusTrialBase A i (e angle) ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 :=
    hBase.symm ▸ ⟨hr,mem_univ _,hy⟩
  have h := congrArg (fun z : UnitAnnulusPhysicalRoot Γ => z.2.2) (hEq t ht (e angle) hangleV hCore hu hb)
  rw [hBase] at h
  simpa only [Function.comp_apply,unitAnnulusTrialDisplacement,unitAnnulusRootNormalAt,e,gaugeTrialInsert] using h.symm

set_option cleanup.letToHave false in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 80000 in
include hcharts in
private theorem gauge_local_representation (x : gP) (hx : x ∈ gS) (θ : Γ) :
    ∃ (v : Γ → gE) (V : Set gE) (φ : ℝ → gE → Vec d),
      ContinuousAt v θ ∧ IsOpen V ∧ v θ + gL x ∈ V ∧
      (∀ t ∈ Ioo (-1 : ℝ) 2, ContDiffOn ℝ ∞ (φ t) V ∧
        ∀ᶠ w : gP × Γ in 𝓝 (x,θ), gField t w.1 w.2 = φ t (v w.2 + gL w.1)) ∧
      ∀ j, ‖iteratedFDeriv ℝ j (fun e => φ 1 e - φ 0 e) (v θ + gL x)‖ ≤ D.bound j * a := by
  have hClosed (p : gP) (hp : p ∈ gS) : p.2.2.1 ∈ Icc (1/2) 2 ∧ p.2.2.2 ∈ closedBall 0 1 :=
    ⟨⟨hp.2.2.1.1.le,hp.2.2.1.2.le⟩, ball_subset_closedBall hp.2.2.2⟩
  obtain ⟨j,c,hc,q,hq,hθ,he⟩ := exists_trial_chart D x θ (hClosed x hx).1 (hClosed x hx).2
    (mem_ball_zero_iff.mp hx.1) (mem_ball_zero_iff.mp hx.2.1)
  let i := C.index j
  let V := ball (unitAnnulusSliceModelParameters B (d := d) c.val) (D.chart j c hc).radius
  obtain ⟨g,hg,hEq,hH⟩ := hcharts j c hc
  let φ (t : ℝ) (e : gE) := unitAnnulusTrialDisplacement A i c.val.2.1 e (g (t,e))
  let inv := (A.param i).symm
  have hθT : θ ∈ (A.param i).target := hθ ▸ (A.param i).map_source hq
  have hθq : inv θ = q := hθ ▸ (A.param i).left_inv hq
  let v (angle : Γ) : gE := (0,(0,inv angle),0,0)
  have hv : ContinuousAt v θ :=
    continuousAt_const.prodMk ((continuousAt_const.prodMk ((A.param i).continuousAt_symm hθT)).prodMk continuousAt_const)
  have hins (w : gP × Γ) : v w.2 + gL w.1 = gaugeTrialInsert (inv w.2) w.1 :=
    (gaugeTrialInsert_eq (B := B) (d := d) (n := n) (l := l) _ _).symm
  have hxV : v θ + gL x ∈ V := by rw [hins (x,θ),hθq]; exact he
  refine ⟨v,V,φ,hv,isOpen_ball,hxV,?_,?_⟩
  · intro t ht
    have hg' : ContDiffOn ℝ ∞ (fun e => g (t,e)) V :=
      hg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => ⟨ht,h⟩)
    have hν : ContDiff ℝ ∞ (fun z : UnitAnnulusSliceUnknowns A i c.val.2.1 => z.2.2.val) :=
      (Submodule.subtypeL (sphericalNormalFiber Γ (A.param i c.val.2.1))).contDiff.comp contDiff_snd.snd
    refine ⟨(D.chart j c hc).normalSmooth.clm_apply (hν.comp_contDiffOn hg'), ?_⟩
    have hdomains := eventually_affine_chart_domain (P := gP) (E := gE) (Ω := Γ) gL
      (v := v) (V := V) (S := gS) (W := (A.param i).target) (x := x) (θ := θ)
      hv isOpen_ball (isOpen_unitAnnulusGaugeInterior (B := B) (d := d) (n := n) D.threshold)
      (A.param i).open_target hxV hx hθT
    filter_upwards [hdomains] with w hw
    obtain ⟨hwV, hwS, hwθ⟩ := hw
    let e := gaugeTrialInsert (inv w.2) w.1
    have he' : e ∈ V := by
      rw [hins w] at hwV
      exact hwV
    have hBase : unitAnnulusTrialBase A i e = (w.1.2.2.1,w.2,w.1.2.2.2) :=
      Prod.ext rfl (Prod.ext ((A.param i).right_inv hwθ) rfl)
    have hp' : unitAnnulusTrialBase A i e ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 :=
      hBase.symm ▸ ⟨(hClosed _ hwS).1,mem_univ _,(hClosed _ hwS).2⟩
    have heq := congrArg (fun z : UnitAnnulusPhysicalRoot Γ => z.2.2)
      (hEq t ht e he' hp' (mem_ball_zero_iff.mp hwS.1) (mem_ball_zero_iff.mp hwS.2.1))
    rw [hins w]
    rw [hBase] at heq
    simpa only [φ,unitAnnulusTrialDisplacement,unitAnnulusRootNormalAt,e,gaugeTrialInsert] using heq.symm
  · intro j
    exact (hH j 0 le_rfl zero_le_one).1 j le_rfl _ hxV

end

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- Restrict the simultaneous chart comparison to each fixed angle. The affine
inclusion of the trial/base variables has norm at most one, preserving the atlas
bounds. Chart inversion in the transverse angular coordinate gives joint continuity
of these jets without differentiating the inverse in the angular coordinate. -/
theorem UnitAnnulusPhysicalComparisonAtlas.Realizes.exists_gaugeEndpointFields
    {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    {D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H}
    {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a : ℝ}
    (h : D.Realizes h₀ h₁ a) : Nonempty (UnitAnnulusGaugeEndpointFields D h₀ h₁ a) := by
  obtain ⟨z,hz,hcharts⟩ := h
  let P := UnitAnnulusGaugeParameters B d n
  let E := UnitAnnulusSliceParameters B l d n
  let _ : NormedAddCommGroup P := Prod.normedAddCommGroup
  let _ : NormedSpace ℝ P := Prod.normedSpace
  let _ : NormedAddCommGroup E := Prod.normedAddCommGroup
  let _ : NormedSpace ℝ E := Prod.normedSpace
  let L : P →L[ℝ] E := gaugeTrialInclusionL
  let S : Set P := unitAnnulusGaugeInterior D.threshold
  let f := unitAnnulusRootNormalAt z
  have ht₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have ht₁ : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have hreg (x : P) (hx : x ∈ S) (θ : Γ) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
      ContDiffAt ℝ ∞ (fun p => f t p θ) x ∧ ∀ j : ℕ,
        ContinuousAt (fun w : P × Γ => iteratedFDeriv ℝ j (fun p => f t p w.2) w.1) (x,θ) := by
    obtain ⟨v,V,φ,hv,hV,hxV,hφ,_⟩ := gauge_local_representation (D := D) (z := z) (a := a) hcharts x hx θ
    have h := continuousAt_restricted_jets (f := f t) L hV (hφ t ht).1 hv hxV (hφ t ht).2
    exact ⟨h.1, fun j => (h.2 j).1⟩
  have hsub (x : P) (hx : x ∈ S) (θ : Γ) :
      let F := fun (p : P) (angle : Γ) => f 1 p angle - f 0 p angle
      ContDiffAt ℝ ∞ (fun p => F p θ) x ∧ ∀ j : ℕ,
        ContinuousAt (fun w : P × Γ => iteratedFDeriv ℝ j (fun p => F p w.2) w.1) (x,θ) ∧
        ‖iteratedFDeriv ℝ j (fun p => F p θ) x‖ ≤ D.bound j * a := by
    obtain ⟨v,V,φ,hv,hV,hxV,hφ,hj⟩ := gauge_local_representation (D := D) (z := z) (a := a) hcharts x hx θ
    exact restricted_difference_jets (f := f) (φ := φ) (v := v) (V := V) (x := x) (θ := θ)
      (M := fun j => D.bound j * a) L
      (norm_gaugeTrialInclusionL (B := B) (l := l) (d := d) (n := n)) hV hv hxV
      (hφ 0 ht₀) (hφ 1 ht₁) hj
  exact ⟨⟨z,hz,gauge_closed_value (D := D) (z := z) (a := a) hcharts,
    gauge_closed_angular_continuity (D := D) (z := z) (a := a) hcharts,fun t ht x hx θ => (hreg x hx θ t ht).1,
    fun t ht j w hw => ((hreg w.1 hw.1 w.2 t ht).2 j).continuousWithinAt,
    fun x hx θ => (hsub x hx θ).1,fun j w hw => ((hsub w.1 hw.1 w.2).2 j).1.continuousWithinAt,
    fun j x hx θ => ((hsub x hx θ).2 j).2⟩⟩

end Schauder.Analyticity
