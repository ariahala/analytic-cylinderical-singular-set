import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerRepresentation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceRemainderLocality

/-! # The geometric high Euler representative of a smooth trial -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxSynthPendingDepth 5 in
set_option cleanup.letToHave false in
/-- Smooth admissible trial fields have the geometric high Euler
representative at each positive point with regular physical frames. -/
theorem HasSimonGaugeModelGeometry.exists_highEulerRepresentative_of_trial
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (D : AnnularChartCover A) {R : ℝ} (T : SimonTranslationTrial A hs k n R)
    {p : Point n} (hp : p ∈ cylinder n R) (hlabel : T.label p ∈ U)
    (hReg : ∀ i x, x ∈ (A.param i).source → 0 < simonAreaFirstJetDensity A v hk i x
      (simonPhysicalFieldJet A T.center T.label T.field p i x)) :
    ∃ z, IsSimonHighEulerRepresentative A hs D v hk T.center T.label T.heightSection p z := by
  let H := simonJacobiFixedField A ∘ T.heightSection
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hField : H =ᶠ[𝓝 p] T.field := by
    filter_upwards [hOpen.mem_nhds hp] with q hq
    exact ContinuousMap.ext (T.heightSection_eq q hq)
  have ha := T.smoothCenter.contDiffAt (hOpen.mem_nhds hp)
  have hb := T.smoothLabel.contDiffAt (hOpen.mem_nhds hp)
  have hH (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
      ContDiffAt ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x) := by
    have hG : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => T.field z.1 (A.param i z.2)) (p,x) :=
      (T.smoothFieldChart i).contDiffAt ((hOpen.prod (A.param i).open_source).mem_nhds
        (show (p,x) ∈ cylinder n R ×ˢ (A.param i).source from ⟨hp,hx⟩))
    apply hG.congr_of_eventuallyEq
    have hFst : Tendsto (fun z : Point n × Vec l => z.1) (𝓝 (p,x)) (𝓝 p) :=
      continuous_fst.tendsto _
    exact (hField.comp_tendsto hFst).mono fun q hq => DFunLike.congr_fun hq _
  have hJet := (simonPhysicalFieldJet_eventuallyEq (A := A) (p := p)
    (a := T.center) (b := T.label) EventuallyEq.rfl EventuallyEq.rfl hField).self_of_nhds
  apply hg.exists_highEulerRepresentative_of_smooth hU hk D T.center T.label T.heightSection p
    hp.1.1 hlabel ha hb hH
  intro i x hx
  rw [hg.simonPhysicalFieldArea_eq_jetDensity hU hk T.center T.label H p i hp.1.1 hx hlabel
    (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp))
    ((hH i x hx).differentiableAt (by simp)), hJet i x]
  exact hReg i x hx

end
end Schauder.Analyticity
