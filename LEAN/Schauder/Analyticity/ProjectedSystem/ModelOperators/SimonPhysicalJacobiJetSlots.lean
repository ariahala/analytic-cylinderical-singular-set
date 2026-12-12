import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiChartArea
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonAreaCovectorSlots
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaUniformTaylor

/-! # The six independent area covectors of the physical field variation -/

namespace Schauder.Analyticity
open Set Filter
open scoped Topology ContDiff
noncomputable section
set_option cleanup.letToHave false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The six independent ambient chart jets realized by unrestricted trial
fields. The angular slot differentiates the divided height at fixed base. -/
def simonPhysicalFieldJet (A : LinkAtlas l Γ) (a : Point n → Vec d) (b : Point n → E)
    (H : Point n → C(Γ,Vec d)) (p : Point n) (i : Fin A.count) (x : Vec l) : SimonAreaFirstJet E n d l :=
  (b p, fderiv ℝ a p, p.1 • fderiv ℝ b p, p.1⁻¹ • H p (A.param i x),
    fderiv ℝ (fun y => H y (A.param i x)) p, p.1⁻¹ • fderiv ℝ (fun y => H p (A.param i y)) x)

variable {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

/-- The relative Gram area built from the reconstructed physical trial is the
independent-slot area density evaluated on its six actual jets. -/
theorem HasSimonGaugeModelGeometry.simonPhysicalFieldArea_eq_jetDensity
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l+1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (p : Point n) (i : Fin A.count) {x : Vec l} (hr : 0 < p.1) (hx : x ∈ (A.param i).source)
    (hbU : b p ∈ U) (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hH : DifferentiableAt ℝ (fun w : Point n × Vec l => H w.1 (A.param i w.2)) (p,x)) :
    simonPhysicalFieldArea A v a b H p i x =
      simonAreaFirstJetDensity A v hk i x (simonPhysicalFieldJet A a b H p i x) := by
  let T := simonEuclideanChartCoords n hk
  have hz := T.apply_symm_apply (p,x)
  have h₁ := hg.regularChartJacobian_physicalFields hU a b H hk i hz hr hx hbU ha hb hH
  obtain ⟨_,_,_,_,hθ,hL,_⟩ := hg
  have hm : (b p,x) ∈ U ×ˢ (A.param i).source := ⟨hbU,hx⟩
  have hn := (hU.prod (A.param i).open_source).mem_nhds hm
  have h₂ := regularChartJacobian_simonTrialChart v H (fun y => (a y,b y)) hk i (T.symm (p,x)) p x hz hr
    (ha.prodMk hb) hH (((hθ i).contDiffAt hn).differentiableAt (by simp))
    (((hL i).contDiffAt hn).differentiableAt (by simp))
  have he := h₁.symm.trans h₂
  rw [mul_assoc] at he
  apply (eq_div_iff (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne').2
  exact (mul_comm _ _).trans (mul_left_cancel₀ (pow_ne_zero _ hr.ne') he)

open private contDiffOn_labelPartial contDiffOn_angularPartial contDiffAt_gram_det_of_columns
  from Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaUniformTaylor

/-- Smooth dependence of the six-slot density on every regular frame in the
gauge family. Positive physical area is the geometric rank hypothesis. -/
theorem HasSimonGaugeModelGeometry.contDiffAt_simonAreaFirstJetDensity_of_pos
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l+1)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (J : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) (hbU : J.1 ∈ U)
    (hpos : 0 < simonAreaFirstJetDensity A v hk i x J) :
    ContDiffAt ℝ ∞ (simonAreaFirstJetDensity (n := n) A v hk i x) J := by
  let Z := SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l
  let θ (y : linkDegreeOneSubspace A k × Vec l) := linkDirection (v y.1) (A.param i y.2)
  let P (y : linkDegreeOneSubspace A k × Vec l) := linkPolarNormalTransportAt (v y.1) (A.param i y.2)
  let βx (z : Z) := (z.1,x)
  have hβx : ContDiffAt ℝ ∞ βx J := contDiffAt_fst.prodMk contDiffAt_const
  have hO := hU.prod (A.param i).open_source
  have hN := hO.mem_nhds (show βx J ∈ U ×ˢ (A.param i).source from ⟨hbU,hx⟩)
  obtain ⟨_,_,_,_,hD,hT,_⟩ := hg
  have hθ : ContDiffAt ℝ ∞ (θ ∘ βx) J := ((hD i).contDiffAt hN).comp J hβx
  have hP : ContDiffAt ℝ ∞ (P ∘ βx) J := ((hT i).contDiffAt hN).comp J hβx
  have hθB := ((contDiffOn_labelPartial hO (hD i)).contDiffAt hN).comp J hβx
  have hθX := ((contDiffOn_angularPartial hO (hD i)).contDiffAt hN).comp J hβx
  have hPB := ((contDiffOn_labelPartial hO (hT i)).contDiffAt hN).comp J hβx
  have hPX := ((contDiffOn_angularPartial hO (hT i)).contDiffAt hN).comp J hβx
  let frame (j : Fin (k+n)) (z : Z) := simonSliceEuclideanJetFrame A v hk i x z.1 z.2.1 z.2.2.1
    z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 j
  have hf (j) : ContDiffAt ℝ ∞ (frame j) J := by
    let u := simonEuclideanChartCoords n hk (EuclideanSpace.single j 1)
    have ha : ContDiffAt ℝ ∞ (fun z : Z => z.2.1 u.1) J := by fun_prop
    have ht : ContDiffAt ℝ ∞ (fun z : Z => z.2.2.1 u.1) J := by fun_prop
    have hq : ContDiffAt ℝ ∞ (fun z : Z => z.2.2.2.1) J := by fun_prop
    have hh : ContDiffAt ℝ ∞ (fun z : Z => z.2.2.2.2.1 u.1) J := by fun_prop
    have hw : ContDiffAt ℝ ∞ (fun z : Z => z.2.2.2.2.2 u.2) J := by fun_prop
    have base := ((((ha.add (hθ.const_smul u.1.1)).add (hθB.clm_apply ht)).add
      ((hPB.clm_apply ht).clm_apply hq)).add (hP.clm_apply hh)).prodMk (contDiffAt_const (c := u.1.2))
    have angle := (((hθX.clm_apply (contDiffAt_const (c := u.2))).add
      ((hPX.clm_apply (contDiffAt_const (c := u.2))).clm_apply hq)).add
      (hP.clm_apply hw)).prodMk (contDiffAt_const (c := (0 : Vec n)))
    exact (splitCoords d n).symm.toContinuousLinearMap.contDiff.contDiffAt.comp J (base.add angle)
  have hd := contDiffAt_gram_det_of_columns hf
  have hn : (Matrix.gram ℝ (fun j => frame j J)).det ≠ 0 := by
    intro hz
    change 0 < Real.sqrt (Matrix.gram ℝ (fun j => frame j J)).det / _ at hpos
    rw [hz,Real.sqrt_zero,zero_div] at hpos
    exact (lt_irrefl _ hpos)
  exact (hd.sqrt hn).div_const _


private theorem fieldJet_affine (a α : Point n → Vec d) (b β : Point n → E)
    (H W : Point n → C(Γ,Vec d)) (p : Point n) (i : Fin A.count) (x : Vec l)
    (ha : DifferentiableAt ℝ a p) (hα : DifferentiableAt ℝ α p)
    (hb : DifferentiableAt ℝ b p) (hβ : DifferentiableAt ℝ β p)
    (hH : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hW : DifferentiableAt ℝ (fun z : Point n × Vec l => W z.1 (A.param i z.2)) (p,x)) (t : ℝ) :
    simonPhysicalFieldJet A (a+t • α) (b+t • β) (H+t • W) p i x =
      simonPhysicalFieldJet A a b H p i x + t • simonPhysicalFieldJet A α β W p i x := by
  have addJ {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f g : X → F} {y : X} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
      fderiv ℝ (fun z => f z + t • g z) y = fderiv ℝ f y + t • fderiv ℝ g y :=
    (hf.hasFDerivAt.add (hg.hasFDerivAt.const_smul t)).fderiv
  have hz := hH.comp p (f := fun p => (p,x)) (differentiableAt_id.prodMk (differentiableAt_const _))
  have hw := hW.comp p (f := fun p => (p,x)) (differentiableAt_id.prodMk (differentiableAt_const _))
  have hx := hH.comp x (f := fun x => (p,x)) ((differentiableAt_const _).prodMk differentiableAt_id)
  have hy := hW.comp x (f := fun x => (p,x)) ((differentiableAt_const _).prodMk differentiableAt_id)
  have hda := (ha.hasFDerivAt.add (hα.hasFDerivAt.const_smul t)).fderiv
  have hdb := (hb.hasFDerivAt.add (hβ.hasFDerivAt.const_smul t)).fderiv
  have hbase := addJ (f := fun q => H q (A.param i x)) (g := fun q => W q (A.param i x)) hz hw
  have hangle := addJ (f := fun y => H p (A.param i y)) (g := fun y => W p (A.param i y)) hx hy
  unfold simonPhysicalFieldJet
  simp only [Prod.smul_mk,Prod.mk_add_mk,Pi.add_apply,Pi.smul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply]
  rw [show fderiv ℝ (a+t • α) p = _ from hda,show fderiv ℝ (b+t • β) p = _ from hdb,hbase,hangle]
  simp only [smul_add,smul_comm p.1 t,smul_comm p.1⁻¹ t]

/-- The covector at a point evaluated on an affine test ray. -/
theorem hasDerivAt_areaJet_ray {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} {J : X} (hF : DifferentiableAt ℝ F J) (T : X) :
    HasDerivAt (fun t : ℝ => F (J+t • T)) (fderiv ℝ F J T) 0 := by
  have hline : HasDerivAt (fun t : ℝ => J+t • T) T 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const T).const_add J
  exact hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

/-- At a regular arbitrary background, the true physical first variation is
the full independent-slot covector applied to the six jets of the test.
No field equation is used. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_physicalFieldArea_eq_covector
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l+1)
    (a α : Point n → Vec d) (b β : Point n → linkDegreeOneSubspace A k)
    (H W : Point n → C(Γ,Vec d)) (p : Point n) (i : Fin A.count) {x : Vec l}
    (hr : 0 < p.1) (hx : x ∈ (A.param i).source) (hbU : b p ∈ U)
    (ha : DifferentiableAt ℝ a p) (hα : DifferentiableAt ℝ α p)
    (hb : DifferentiableAt ℝ b p) (hβ : DifferentiableAt ℝ β p)
    (hH : DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hW : DifferentiableAt ℝ (fun z : Point n × Vec l => W z.1 (A.param i z.2)) (p,x))
    (hreg : 0 < simonPhysicalFieldArea A v a b H p i x) :
    HasDerivAt (fun t : ℝ => simonPhysicalFieldArea A v (a+t • α) (b+t • β) (H+t • W) p i x)
      (fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (simonPhysicalFieldJet A a b H p i x)
        (simonPhysicalFieldJet A α β W p i x)) 0 := by
  let J := simonPhysicalFieldJet A a b H p i x
  let T := simonPhysicalFieldJet A α β W p i x
  let F := simonAreaFirstJetDensity (n := n) A v hk i x
  have hpos : 0 < F J := by
    rw [hg.simonPhysicalFieldArea_eq_jetDensity hU hk a b H p i hr hx hbU ha hb hH] at hreg
    exact hreg
  have hF := (hg.contDiffAt_simonAreaFirstJetDensity_of_pos hU hk i hx J hbU hpos).differentiableAt (by simp)
  apply (hasDerivAt_areaJet_ray hF T).congr_of_eventuallyEq
  have hn : ∀ᶠ t : ℝ in 𝓝 0, b p + t • β p ∈ U := by
    have hcont : Continuous (fun t : ℝ => b p + t • β p) := continuous_const.add (continuous_id.smul continuous_const)
    exact hcont.continuousAt (hU.mem_nhds (show b p + (0:ℝ) • β p ∈ U by simpa only [zero_smul,add_zero] using hbU))
  filter_upwards [hn] with t ht
  have hfield := hg.simonPhysicalFieldArea_eq_jetDensity hU hk (a+t • α) (b+t • β) (H+t • W)
    p i hr hx ht (ha.add (hα.const_smul t)) (hb.add (hβ.const_smul t)) (hH.add (hW.const_smul t))
  exact hfield.trans (congrArg F (fieldJet_affine a α b β H W p i x ha hα hb hβ hH hW t))


end
end Schauder.Analyticity
