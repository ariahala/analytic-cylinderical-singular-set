import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonPhysicalGaugeSmallness

/-! # Smoothness of the physical parametrization in all base and link directions -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

variable {l d n k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- Division by the positive radial coordinate preserves the joint smoothness
proved by the mixed-chart implicit function theorem. -/
theorem SimonPhysicalSlice.dividedHeight_chart_smooth
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (i : Fin A.count) :
    ContDiffOn ℝ ∞ (fun z : Point n × Vec l => P.dividedHeight z.1 (A.param i z.2))
      ((⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val) ×ˢ (A.param i).source) := by
  intro z hz
  obtain ⟨c,hc⟩ := mem_iUnion.mp hz.1
  have hr : z.1.1 ≠ 0 := (radial_pos_of_mem_physicalAnnularBaseBall c.property.1.1 hc).ne'
  have hrad : ContDiffAt ℝ ∞ (fun w : Point n × Vec l => w.1.1) z :=
    contDiffAt_fst.comp z contDiffAt_fst
  exact ((hrad.inv hr).contDiffWithinAt.smul ((P.height_chart_smooth i) z hz))

/-- In each link chart the physical parametrization is jointly smooth wherever
the deformed-link parameter lies in its open chart of integrable links. -/
theorem SimonPhysicalSlice.contDiffAt_simonSlicePoint_chart
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (i : Fin A.count) {p : Point n} {x : Vec l}
    (hp : p ∈ ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val)
    (hx : x ∈ (A.param i).source) (hb : (P.gauge p).2 ∈ U) :
    ContDiffAt ℝ ∞ (fun z : Point n × Vec l => simonSlicePoint v P.height P.gauge z.1 (A.param i z.2)) (p,x) := by
  obtain ⟨D,parent,hidx,hg⟩ := hmodel
  let z := (p,x)
  let O := ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val
  have ho : IsOpen O := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
  have hz : z ∈ O ×ˢ (A.param i).source := ⟨hp,hx⟩
  have hG := (P.gauge_smooth.contDiffAt (ho.mem_nhds hp)).comp z (contDiffAt_fst (p := z))
  let t (w : Point n × Vec l) := ((P.gauge w.1).2,w.2)
  have ht : ContDiffAt ℝ ∞ t z := hG.snd.prodMk contDiffAt_snd
  have hpt : t z ∈ U ×ˢ (A.param i).source := ⟨hb,hx⟩
  have htopen := hU.prod (A.param i).open_source
  have hdir := ((hg.2.1 i).contDiffAt (htopen.mem_nhds hpt)).comp z ht
  have htransport := ((hg.2.2.1 i).contDiffAt (htopen.mem_nhds hpt)).comp z ht
  have hheight := (P.height_chart_smooth i).contDiffAt ((ho.prod (A.param i).open_source).mem_nhds hz)
  have hr : ContDiffAt ℝ ∞ (fun w : Point n × Vec l => w.1.1) z := contDiffAt_fst.comp z contDiffAt_fst
  have hy : ContDiffAt ℝ ∞ (fun w : Point n × Vec l => w.1.2) z := contDiffAt_snd.comp z contDiffAt_fst
  exact ((hG.fst.add (hr.smul hdir)).add (htransport.clm_apply hheight)).prodMk hy

/-- Joint smoothness on every covered subdomain on which the gauge label
stays in the model parameter domain. -/
theorem SimonPhysicalSlice.contDiffOn_simonSlicePoint_chart
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (i : Fin A.count) {S : Set (Point n)}
    (hS : S ⊆ ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val)
    (hb : ∀ p ∈ S, (P.gauge p).2 ∈ U) :
    ContDiffOn ℝ ∞ (fun z : Point n × Vec l => simonSlicePoint v P.height P.gauge z.1 (A.param i z.2))
      (S ×ˢ (A.param i).source) :=
  fun z hz => (P.contDiffAt_simonSlicePoint_chart hU hmodel i (hS hz.1) hz.2 (hb z.1 hz.1)).contDiffWithinAt

/-- On the entire punctured Simon base the previously proved size estimate
places every label in the model domain once its uniform smallness threshold
fits inside a closed parameter ball. -/
theorem SimonPhysicalSlice.contDiffOn_simonSlicePoint_chart_simonBase
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    {r₀ : ℝ} (hrU : closedBall 0 r₀ ⊆ U)
    (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {s : ℕ} {H : ℝ} {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (H*ε)) (hsmall : (H+2*C)*ε ≤ r₀)
    (i : Fin A.count) :
    ContDiffOn ℝ ∞ (fun z : Point n × Vec l => simonSlicePoint v P.height P.gauge z.1 (A.param i z.2))
      ((Ioo (0:ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source) := by
  apply P.contDiffOn_simonSlicePoint_chart hU hmodel i (simonBase_subset_iUnion_physicalAnnularBaseBall τ)
  intro p hp
  apply hrU
  apply mem_closedBall_zero_iff.mpr
  have h := P.gaugeSmallness hτ₁ hσ hε hC hfrozen ⟨p.2,hp.2⟩ hp.1
  have hpos : 0 ≤ ‖(P.gauge p).1 - Φ p.2‖/p.1 := div_nonneg (norm_nonneg _) hp.1.1.le
  exact (le_add_of_nonneg_left hpos).trans (h.trans hsmall)

end Schauder.Analyticity
