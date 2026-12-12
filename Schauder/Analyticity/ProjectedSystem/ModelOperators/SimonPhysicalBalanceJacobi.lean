import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactAreaDominationSmooth
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalBalanceJacobiDensity

/-! # The mixed derivative of the physical three-field area density -/

namespace Schauder.Analyticity

set_option cleanup.letToHave false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 60000

open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

/-- Smooth dependence of the actual physical area on two simultaneous field
parameters at the model cone. Only derivatives of the input fields are assumed. -/
theorem HasSimonGaugeModelGeometry.contDiffAt_physicalFieldArea_plane
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (a α : Point n → Vec d) (b β : Point n → linkDegreeOneSubspace A k)
    (H W : Point n → C(Γ,Vec d)) (p : Point n) (i : Fin A.count) {x : Vec l}
    (hp : 0 < p.1) (hx : x ∈ (A.param i).source)
    (ha : ContDiffAt ℝ 3 a p) (hα : ContDiffAt ℝ 3 α p)
    (hb : ContDiffAt ℝ 3 b p) (hβ : ContDiffAt ℝ 3 β p)
    (hH : ContDiffAt ℝ 3 (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hW : ContDiffAt ℝ 3 (fun z : Point n × Vec l => W z.1 (A.param i z.2)) (p,x)) :
    ContDiffAt ℝ 2 (fun z : (ℝ × ℝ) × Point n × Vec l => simonPhysicalFieldArea A v
      (z.1.1 • a + z.1.2 • α) (z.1.1 • b + z.1.2 • β) (z.1.1 • H + z.1.2 • W) z.2.1 i z.2.2) (0,p,x) := by
  let E := ℝ × ℝ
  let Z := E × (Point n × Vec l)
  let z₀ : Z := (0,(p,x))
  let T (z : Z) := z.1.1 • a z.2.1 + z.1.2 • α z.2.1
  let B (z : Z) := z.1.1 • b z.2.1 + z.1.2 • β z.2.1
  let N (z : Z) := z.1.1 • H z.2.1 (A.param i z.2.2) + z.1.2 • W z.2.1 (A.param i z.2.2)
  let Y (e : E) (q : Point n) (θ : Γ) :=
    (simonSlicePoint v (e.1 • H + e.2 • W) (fun q =>
      (e.1 • a q + e.2 • α q,e.1 • b q + e.2 • β q)) q θ).1 - q.1 • θ.val
  have ht : ContDiffAt ℝ 3 (fun z : Z => z.1.1) z₀ := contDiffAt_fst.comp _ contDiffAt_fst
  have hs' : ContDiffAt ℝ 3 (fun z : Z => z.1.2) z₀ := contDiffAt_snd.comp _ contDiffAt_fst
  have hq : ContDiffAt ℝ 3 (fun z : Z => z.2.1) z₀ := contDiffAt_fst.comp _ contDiffAt_snd
  have hy : ContDiffAt ℝ 3 (fun z : Z => z.2.2) z₀ := contDiffAt_snd.comp _ contDiffAt_snd
  have hr : ContDiffAt ℝ 3 (fun z : Z => z.2.1.1) z₀ := contDiffAt_fst.comp _ hq
  have hT : ContDiffAt ℝ 3 T z₀ := (ht.smul (ha.comp _ hq)).add (hs'.smul (hα.comp _ hq))
  have hB : ContDiffAt ℝ 3 B z₀ := (ht.smul (hb.comp _ hq)).add (hs'.smul (hβ.comp _ hq))
  have hN : ContDiffAt ℝ 3 N z₀ :=
    (ht.smul (hH.comp z₀ (f := fun z : Z => z.2) contDiffAt_snd)).add (hs'.smul (hW.comp z₀ (f := fun z : Z => z.2) contDiffAt_snd))
  obtain ⟨_,_,_,hg⟩ := hg
  have hmem : (B z₀,x) ∈ U ×ˢ (A.param i).source := by simpa [B,z₀] using And.intro h₀ hx
  have hdir := (((hg.2.1 i).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds hmem)).of_le
    (show (3 : ℕ∞ω) ≤ ∞ by simp)).comp z₀ (hB.prodMk hy)
  have htr := (((hg.2.2.1 i).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds hmem)).of_le
    (show (3 : ℕ∞ω) ≤ ∞ by simp)).comp z₀ (hB.prodMk hy)
  have hθ := ((A.smooth_param i 3).contDiffAt ((A.param i).open_source.mem_nhds hx)).comp z₀ hy
  have hY : ContDiffAt ℝ 3 (fun z : Z => Y z.1 z.2.1 (A.param i z.2.2)) z₀ :=
    ((hT.add (hr.smul hdir)).add (htr.clm_apply hN)).sub (hr.smul hθ)
  have hzero (q : Point n) (θ : Γ) : Y 0 q θ = 0 := by
    simp [Y,simonSlicePoint,hv,linkDirection,hs θ]
  exact contDiffAt_simonModelDisplacedAreaDensity_family_zero hs Y hzero i hp hx hY

/-- Linearization of the exact physical first variation at the cone in a
second triple of fields, pointwise on a link chart. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_simonPhysicalFieldFirstVariation
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (a α : Point n → Vec d) (b β : Point n → linkDegreeOneSubspace A k)
    (H W : Point n → C(Γ,Vec d)) (p : Point n) (i : Fin A.count) {x : Vec l}
    (hp : 0 < p.1) (hx : x ∈ (A.param i).source)
    (ha : ContDiffAt ℝ 3 a p) (hα : ContDiffAt ℝ 3 α p)
    (hb : ContDiffAt ℝ 3 b p) (hβ : ContDiffAt ℝ 3 β p)
    (hH : ContDiffAt ℝ 3 (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hW : ContDiffAt ℝ 3 (fun z : Point n × Vec l => W z.1 (A.param i z.2)) (p,x)) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => simonPhysicalFieldArea A v
        (s • a + t • α) (s • b + t • β) (s • H + t • W) p i x) 0)
      ((simonModelDisplacedAreaHessian A (simonModelSliceDisplacement v (a+α) (b+β) (H+W)) p i x -
        simonModelDisplacedAreaHessian A (simonModelSliceDisplacement v (a-α) (b-β) (H-W)) p i x) / 4) 0 := by
  let f (e : ℝ × ℝ) := simonPhysicalFieldArea A v (e.1 • a + e.2 • α)
    (e.1 • b + e.2 • β) (e.1 • H + e.2 • W) p i x
  have hj := hg.contDiffAt_physicalFieldArea_plane hU h₀ hv a α b β H W p i hp hx ha hα hb hβ hH hW
  have hf : ContDiffAt ℝ 2 f 0 := hj.comp (0 : ℝ × ℝ) (f := fun e : ℝ × ℝ => (e,p,x))
    (contDiffAt_id.prodMk contDiffAt_const)
  have ah (t : ℝ) : t • (H+W) = t • H + t • W := by
    funext q
    apply ContinuousMap.ext
    intro θ
    change t • (H q θ + W q θ) = t • H q θ + t • W q θ
    exact smul_add _ _ _
  have sh (t : ℝ) : t • (H-W) = t • H + (-t) • W := by
    funext q
    apply ContinuousMap.ext
    intro θ
    change t • (H q θ - W q θ) = t • H q θ + (-t) • W q θ
    rw [smul_sub,neg_smul,sub_eq_add_neg]
  have hplus : (fun t : ℝ => f (t,t)) = simonModelDisplacedAreaDensity A
      (simonModelSliceDisplacement v (a+α) (b+β) (H+W)) p i x := by
    funext t
    rw [simonModelDisplacedAreaDensity_eq_physicalFieldArea,ah,smul_add,smul_add]
  have hminus : (fun t : ℝ => f (t,-t)) = simonModelDisplacedAreaDensity A
      (simonModelSliceDisplacement v (a-α) (b-β) (H-W)) p i x := by
    funext t
    rw [simonModelDisplacedAreaDensity_eq_physicalFieldArea,sh,smul_sub,smul_sub]
    simp only [f,neg_smul,sub_eq_add_neg]
  have htest := hasDerivAt_areaFirstVariation_polarization f hf
  rw [hplus,hminus] at htest
  exact htest


private theorem hasDerivAt_integral_one_of_compact {m l : ℕ}
    {F : ℝ → Point m × Vec l → ℝ} {G : Point m × Vec l → ℝ} {B K : Set (Point m × Vec l)}
    (hB : MeasurableSet B) (hBK : B ⊆ K) (hK : IsCompact K)
    (hF : ∀ z ∈ K, ContDiffAt ℝ 1 F.uncurry (0,z))
    (hG : ∀ z ∈ B, HasDerivAt (fun s => F s z) (G z) 0) :
    HasDerivAt (fun s => ∫ z in B, F s z) (∫ z in B, G z) 0 := by
  let O := {z | ContDiffAt ℝ 1 F.uncurry z}
  have hO : IsOpen O := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ 1 F.uncurry z from hz).eventually (by decide)
  have hprod : ({0} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    exact (show t = 0 from ht) ▸ hF _ hz
  obtain ⟨u,w,hu,_,hu₀,hw,huw⟩ := generalized_tube_lemma isCompact_singleton hK hO hprod
  have h := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (f := F)
    (hu.mem_nhds (hu₀ (mem_singleton 0))) hK ((measure_mono hBK).trans_lt hK.measure_lt_top).ne
    hBK (fun z hz => (show ContDiffAt ℝ 1 F.uncurry z from huw ⟨hz.1,hw hz.2⟩).contDiffWithinAt)
  let D := fun z => fderiv ℝ (fun s => F s z) 0
  have he : (∫ z in B, D z) 1 = ∫ z in B, D z 1 :=
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).symm.toLinearIsometry.integral_comp_comm D).symm
  apply h.hasDerivAt.congr_deriv
  exact he.trans (setIntegral_congr_fun hB fun z hz => (hG z hz).deriv)

open private contDiffOn_chartDensity from Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients

/-- Linearization of the actual weighted weak area first variation on a
measurable compactly contained chart patch. The test and the background
direction enter the same physical slice reconstruction. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_integral_physicalFieldFirstVariation
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (a α : Point n → Vec d) (b β : Point n → linkDegreeOneSubspace A k)
    (H W : Point n → C(Γ,Vec d)) (i : Fin A.count) {B K : Set (Point n × Vec l)}
    (hB : MeasurableSet B) (hBK : B ⊆ K) (hK : IsCompact K)
    (hp : ∀ z ∈ K, 0 < z.1.1) (hx : ∀ z ∈ K, z.2 ∈ (A.param i).source)
    (ha : ∀ z ∈ K, ContDiffAt ℝ 3 a z.1) (hα : ∀ z ∈ K, ContDiffAt ℝ 3 α z.1)
    (hb : ∀ z ∈ K, ContDiffAt ℝ 3 b z.1) (hβ : ∀ z ∈ K, ContDiffAt ℝ 3 β z.1)
    (hH : ∀ z ∈ K, ContDiffAt ℝ 3 (fun y : Point n × Vec l => H y.1 (A.param i y.2)) z)
    (hW : ∀ z ∈ K, ContDiffAt ℝ 3 (fun y : Point n × Vec l => W y.1 (A.param i y.2)) z) :
    let weight := fun z : Point n × Vec l =>
      z.1.1^(k-1) * Real.sqrt (linkChartMetric (A.param i) z.2).det
    HasDerivAt (fun s : ℝ => ∫ z in B, weight z * deriv (fun t : ℝ => simonPhysicalFieldArea A v
      (s • a + t • α) (s • b + t • β) (s • H + t • W) z.1 i z.2) 0)
      (∫ z in B, weight z * ((simonModelDisplacedAreaHessian A
        (simonModelSliceDisplacement v (a+α) (b+β) (H+W)) z.1 i z.2 -
        simonModelDisplacedAreaHessian A
        (simonModelSliceDisplacement v (a-α) (b-β) (H-W)) z.1 i z.2) / 4)) 0 := by
  intro weight
  let X := Point n × Vec l
  let area (e : ℝ × ℝ) (z : X) := simonPhysicalFieldArea A v
    (e.1 • a + e.2 • α) (e.1 • b + e.2 • β) (e.1 • H + e.2 • W) z.1 i z.2
  apply hasDerivAt_integral_one_of_compact hB hBK hK
  · intro z hz
    have h := hg.contDiffAt_physicalFieldArea_plane hU h₀ hv a α b β H W z.1 i
      (hp z hz) (hx z hz) (ha z hz) (hα z hz) (hb z hz) (hβ z hz) (hH z hz) (hW z hz)
    have hts : ContDiffAt ℝ 2 (Function.uncurry (fun (y : ℝ × X) (t : ℝ) =>
        area (y.1,t) y.2)) ((0,z),0) := by
      apply h.comp ((0,z),0) (f := fun w : (ℝ × X) × ℝ => ((w.1.1,w.2),w.1.2))
      exact ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd).prodMk
        (contDiffAt_snd.comp _ contDiffAt_fst)
    have hJ := (hts.fderiv (g := fun _ => (0:ℝ)) (m := 1) contDiffAt_const (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    have hrad : ContDiffAt ℝ 1 (fun y : ℝ × X => y.2.1.1) (0,z) :=
      contDiffAt_fst.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)
    have hangle : ContDiffAt ℝ 1 (fun y : ℝ × X => y.2.2) (0,z) := contDiffAt_snd.comp _ contDiffAt_snd
    have hmass := (((contDiffOn_chartDensity A i).contDiffAt ((A.param i).open_source.mem_nhds
      (hx z hz))).of_le (m := 1) (by norm_num)).comp (0,z) hangle
    exact ((hrad.pow _).mul hmass).mul hJ
  · intro z hz
    have hz' := hBK hz
    exact (hg.hasDerivAt_simonPhysicalFieldFirstVariation hU h₀ hv a α b β H W z.1 i
      (hp z hz') (hx z hz') (ha z hz') (hα z hz') (hb z hz') (hβ z hz')
      (hH z hz') (hW z hz')).const_mul (weight z)

end
end Schauder.Analyticity
