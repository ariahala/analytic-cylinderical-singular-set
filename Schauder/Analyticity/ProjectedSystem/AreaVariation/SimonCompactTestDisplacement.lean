import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelIntegratedSliceArea
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeAngularLift
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalModelJets

/-! # Regularity of the simultaneous compactly supported Simon variation -/

namespace Schauder.Analyticity

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

/-- A compactly supported label stays in the family domain for one time
neighborhood shared by every point of the cylinder. -/
theorem eventually_simonTestLabel_mem (hU : IsOpen U) (h₀ : 0 ∈ U)
    (b : Point n → linkDegreeOneSubspace A k) (hb : Continuous b) (hc : HasCompactSupport b) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ p, t • b p ∈ U := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ tsupport b, t • b p ∈ U := by
    apply hc.isCompact.eventually_forall_of_forall_eventually
    intro p _
    exact (continuous_fst.smul (hb.comp continuous_snd)).continuousAt
      (hU.mem_nhds (show (0 : ℝ) • b p ∈ U by rwa [zero_smul]))
  filter_upwards [hnear] with t ht
  intro p
  by_cases hp : p ∈ tsupport b
  · exact ht p hp
  · simpa only [image_eq_zero_of_notMem_tsupport hp,smul_zero] using h₀

set_option maxHeartbeats 600000 in
/-- The simultaneous physical displacement is jointly smooth wherever its label lies
in the open domain of the normalized family. -/
theorem HasSimonGaugeModelGeometry.contDiffAt_compactTestDisplacement_chart
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2))
      (univ ×ˢ (A.param i).source))
    (i : Fin A.count) {t : ℝ} {p : Point n} {x : Vec l}
    (ht : t • b p ∈ U) (hx : x ∈ (A.param i).source) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Point n × Vec l =>
      simonModelSliceDisplacement v a b H z.1 z.2.1 (A.param i z.2.2)) (t,p,x) := by
  obtain ⟨_,_,_,_,hdir,htr,_⟩ := hg
  let z := (t,p,x)
  let P := ℝ × Point n × Vec l
  have htime : ContDiffAt ℝ ∞ (fun w : P => w.1) z := contDiffAt_fst
  have hbase : ContDiffAt ℝ ∞ (fun w : P => w.2.1) z := contDiffAt_fst.comp z contDiffAt_snd
  have hr := hbase.fst
  have hang : ContDiffAt ℝ ∞ (fun w : P => w.2.2) z := contDiffAt_snd.comp z contDiffAt_snd
  have hpar := (htime.smul (hb.contDiffAt.comp z hbase)).prodMk hang
  have hm : (t • b p,x) ∈ U ×ˢ (A.param i).source := ⟨ht,hx⟩
  have hnb := (hU.prod (A.param i).open_source).mem_nhds hm
  have hdir' := ((hdir i).contDiffAt hnb).comp z hpar
  have htr' := ((htr i).contDiffAt hnb).comp z hpar
  have hheight := ((hH i).contDiffAt ((isOpen_univ.prod (A.param i).open_source).mem_nhds
    (show (p,x) ∈ univ ×ˢ (A.param i).source from ⟨mem_univ _,hx⟩))).comp z contDiffAt_snd
  have hchart := (contDiffOn_infty.mpr (A.smooth_param i)).contDiffAt ((A.param i).open_source.mem_nhds hx)
  have htheta := hchart.comp z (f := fun w : P => w.2.2) hang
  exact (((htime.smul (ha.contDiffAt.comp z hbase)).add (hr.smul hdir')).add
    (htr'.clm_apply (htime.smul hheight))).sub (hr.smul htheta)

open private hasDerivAt_timeSlice from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation
open private contDiffAt_spatialJet from Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalModelJets

private theorem contDiffAt_testTimeDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → Vec d} {z : ℝ × E} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun w : ℝ × E => deriv (fun t => f (t,w.2)) w.1) z := by
  apply ((hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((1:ℝ),(0:E))))).congr_of_eventuallyEq
  filter_upwards [(hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with w hw
  exact (hasDerivAt_timeSlice (hw.differentiableAt one_ne_zero)).deriv

private theorem contMDiff_testField_of_chart (F : Γ → Vec d)
    (h : ∀ i x, x ∈ (A.param i).source → ContDiffAt ℝ 1 (fun y => F (A.param i y)) x) :
    letI := A.chartedSpace
    ContMDiff (𝓘(ℝ,Vec l)) (𝓘(ℝ,Vec d)) 1 F := by
  let _ := A.chartedSpace
  intro θ
  let i := (A.covers θ).choose
  let X := A.param i
  have ht : θ ∈ X.target := (A.covers θ).choose_spec
  have hF := h i _ (X.map_target ht)
  apply contMDiffAt_iff.mpr
  refine ⟨?_,hF.contDiffWithinAt⟩
  apply (hF.continuousAt.comp (X.continuousAt_symm ht)).congr
  filter_upwards [X.open_target.mem_nhds ht] with θ' ht' using congrArg F (X.right_inv ht')

private theorem contDiff_testField_of_jointChart [CompactSpace Γ] (m : ℕ) (F : Point n → C(Γ,Vec d))
    (h : ∀ (p : Point n) i x, x ∈ (A.param i).source →
      ContDiffAt ℝ ∞ (fun z : Point n × Vec l => F z.1 (A.param i z.2)) (p,x)) :
    ContDiff ℝ m F := by
  apply contDiffOn_univ.mp
  apply (contDiffOn_continuousMap_of_pointwise_jets isOpen_univ F m ?_ ?_).1
  · intro p _ θ
    obtain ⟨i,hi⟩ := A.covers θ
    let X := A.param i
    rw [← X.right_inv hi]
    exact ((h p i _ (X.map_target hi)).comp p (contDiffAt_id.prodMk contDiffAt_const)).of_le (show (m : ℕ∞ω) ≤ ∞ by simp)
  · intro j hj z _
    obtain ⟨i,hi⟩ := A.covers z.2
    let X := A.param i
    let q := X.symm z.2
    let g (w : Vec l × Point n) := F w.2 (X w.1)
    have hg : ContDiffAt ℝ ∞ g (q,z.1) :=
      (h z.1 i q (X.map_target hi)).comp (q,z.1) (f := fun w : Vec l × Point n => (w.2,w.1))
        (contDiffAt_snd.prodMk contDiffAt_fst)
    have hjet := (contDiffAt_spatialJet g (q,z.1) hg j).continuousAt
    have hcoord : ContinuousAt (fun w : Point n × Γ => (X.symm w.2,w.1)) z :=
      ((X.continuousAt_symm hi).comp continuousAt_snd).prodMk continuousAt_fst
    apply ((hjet.comp (f := fun w : Point n × Γ => (X.symm w.2,w.1)) (x := z) hcoord).congr ?_).continuousWithinAt
    filter_upwards [continuousAt_snd (X.open_target.mem_nhds hi)] with w hw
    simp only [Function.comp_apply,g,X.right_inv hw]

/-- Joint chart smoothness gives every finite base derivative in the uniform norm on
the compact link. -/
theorem contDiff_of_simonTestHeight_chart [CompactSpace Γ] (m : ℕ) (H : Point n → C(Γ,Vec d))
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2))
      (univ ×ˢ (A.param i).source)) : ContDiff ℝ m H :=
  contDiff_testField_of_jointChart m H fun p i _ hx =>
    (hH i).contDiffAt ((isOpen_univ.prod (A.param i).open_source).mem_nhds ⟨mem_univ p,hx⟩)

/-- Joint smoothness in the reference charts gives continuous differentiability of the
test height in the uniform angular norm. -/
theorem contDiff_one_of_simonTestHeight_chart [CompactSpace Γ] (H : Point n → C(Γ,Vec d))
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2))
      (univ ×ˢ (A.param i).source)) : ContDiff ℝ 1 H :=
  contDiff_of_simonTestHeight_chart 1 H hH

/-- The model displacement of three smooth tests supported in a positive compact set
has the time and space regularity required for integrated cone stationarity. -/
theorem HasSimonGaugeModelGeometry.compactTestDisplacementRegularity [CompactSpace Γ]
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2))
      (univ ×ˢ (A.param i).source))
    (K : Set (Point n)) (hK : IsCompact K) (hpos : ∀ p ∈ K, 0 < p.1)
    (hKa : tsupport a ⊆ K) (hKb : tsupport b ⊆ K) (hKH : tsupport H ⊆ K) :
    SimonModelDisplacementRegularity A (simonModelSliceDisplacement v a b H) := by
  let D := simonModelSliceDisplacement v a b H
  let X (p : Point n) (θ : Γ) := deriv (deriv (fun t => D t p θ)) 0
  have hD (p : Point n) (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
      ContDiffAt ℝ ∞ (fun z : ℝ × Point n × Vec l => D z.1 z.2.1 (A.param i z.2.2)) (0,p,x) :=
    hg.contDiffAt_compactTestDisplacement_chart hU a b H ha hb hH i (by rwa [zero_smul]) hx
  have hX (p : Point n) (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
      ContDiffAt ℝ ∞ (fun w : Point n × Vec l => X w.1 (A.param i w.2)) (p,x) :=
    (contDiffAt_testTimeDerivative (contDiffAt_testTimeDerivative (hD p i x hx))).comp (p,x)
      (contDiffAt_const.prodMk contDiffAt_id)
  let _ := A.chartedSpace
  have hXM (p : Point n) : ContMDiff (𝓘(ℝ,Vec l)) (𝓘(ℝ,Vec d)) 1 (X p) :=
    contMDiff_testField_of_chart _ fun i x hx =>
      ((hX p i x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have hc (p : Point n) : Continuous (X p) := (hXM p).continuous
  let Y := simonContinuousDisplacementAcceleration D hc
  have hsupp : tsupport Y ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra hn
    have az := image_eq_zero_of_notMem_tsupport (fun hm => hn (hKa hm))
    have bz := image_eq_zero_of_notMem_tsupport (fun hm => hn (hKb hm))
    have Hz := image_eq_zero_of_notMem_tsupport (fun hm => hn (hKH hm))
    apply hp
    ext θ
    simp [Y,simonContinuousDisplacementAcceleration,D,simonModelSliceDisplacement,simonSlicePoint,az,bz,Hz]
  refine ⟨?_,?_,hc,contDiff_testField_of_jointChart 1 Y hX,
    hK.of_isClosed_subset (isClosed_tsupport Y) hsupp,fun p hp => hpos p (hsupp hp),hXM⟩
  · intro p _ i x hx
    exact ((hD p i x hx).comp (0,p)
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))).of_le (show (3 : ℕ∞ω) ≤ ∞ by norm_num)
  · intro p _ i x hx
    exact ((hD p i x hx).comp (0,x)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).of_le (show (3 : ℕ∞ω) ≤ ∞ by norm_num)

end
end Schauder.Analyticity
