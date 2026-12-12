import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceJointSmooth

/-! # Smooth physical paths from height, translation, and link-parameter variations -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The actual physical path which adds the three source variations before
reconstructing the deformed link and its transported normal height. -/
noncomputable def tripleVariationPath (δh : Point n → C(Γ,Vec d))
    (δg : Point n → Vec d × ↥(linkDegreeOneSubspace A k)) (t : ℝ) (p : Point n) (θ : Γ) : Vec (d+n) :=
  (splitCoords d n).symm (simonSlicePoint v (fun a => P.height a + t • δh a)
    (fun a => P.gauge a + t • δg a) p θ)

@[simp] theorem tripleVariationPath_zero (δh : Point n → C(Γ,Vec d))
    (δg : Point n → Vec d × ↥(linkDegreeOneSubspace A k)) (p : Point n) (θ : Γ) :
    P.tripleVariationPath δh δg 0 p θ = (splitCoords d n).symm (simonSlicePoint v P.height P.gauge p θ) := by
  simp [tripleVariationPath,simonSlicePoint,ContinuousMap.smul_apply]

set_option cleanup.letToHave false in
/-- The three varied fields produce a jointly smooth physical deformation near
time zero, in each actual angular chart. -/
theorem contDiffAt_tripleVariationPath (δh : Point n → C(Γ,Vec d))
    (δg : Point n → Vec d × ↥(linkDegreeOneSubspace A k))
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v) (i : Fin A.count)
    {p : Point n} {x : Vec l} (hp : p ∈ ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val)
    (hx : x ∈ (A.param i).source) (hb : (P.gauge p).2 ∈ U)
    (hδh : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => δh z.1 (A.param i z.2)) (p,x))
    (hδg : ContDiffAt ℝ ∞ δg p) :
    ContDiffAt ℝ ∞ (fun w : (Point n × Vec l) × ℝ => P.tripleVariationPath δh δg w.2 w.1.1 (A.param i w.1.2)) ((p,x),0) := by
  obtain ⟨D,parent,hidx,hg⟩ := hmodel
  let z := ((p,x),(0:ℝ))
  let O := ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val
  have ho : IsOpen O := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
  have hproj : ContDiffAt ℝ ∞ (fun w : (Point n × Vec l) × ℝ => w.1.1) z :=
    contDiffAt_fst.comp z contDiffAt_fst
  have hangle : ContDiffAt ℝ ∞ (fun w : (Point n × Vec l) × ℝ => w.1.2) z :=
    contDiffAt_snd.comp z contDiffAt_fst
  have hG := (P.gauge_smooth.contDiffAt (ho.mem_nhds hp)).comp z hproj
  let g (w : (Point n × Vec l) × ℝ) := P.gauge w.1.1 + w.2 • δg w.1.1
  have hg' : ContDiffAt ℝ ∞ g z := hG.add (contDiffAt_snd.smul (hδg.comp z hproj))
  let param (w : (Point n × Vec l) × ℝ) := ((g w).2, w.1.2)
  have hp' : param z ∈ U ×ˢ (A.param i).source := by simpa [param,g,z] using And.intro hb hx
  have ht : ContDiffAt ℝ ∞ param z := hg'.snd.prodMk hangle
  have hdir := ((hg.2.1 i).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds hp')).comp z ht
  have htr := ((hg.2.2.1 i).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds hp')).comp z ht
  have hheight := ((P.height_chart_smooth i).contDiffAt ((ho.prod (A.param i).open_source).mem_nhds
    (show (p,x) ∈ O ×ˢ (A.param i).source from ⟨hp,hx⟩))).comp z contDiffAt_fst
  have hheight' := hheight.add (contDiffAt_snd.smul (hδh.comp z contDiffAt_fst))
  have htang := (hg'.fst.add ((contDiffAt_fst.comp z hproj).smul hdir)).add (htr.clm_apply hheight')
  exact (splitCoords d n).symm.contDiff.contDiffAt.comp z (htang.prodMk (contDiffAt_snd.comp z hproj))

/-- The time derivative of a smooth triple variation, including the variation
of the normal transport, is a smooth field of positions on each link chart. -/
theorem contDiffAt_tripleVariationVelocity (δh : Point n → C(Γ,Vec d))
    (δg : Point n → Vec d × ↥(linkDegreeOneSubspace A k))
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v) (i : Fin A.count)
    {p : Point n} {x : Vec l} (hp : p ∈ ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val)
    (hx : x ∈ (A.param i).source) (hb : (P.gauge p).2 ∈ U)
    (hδh : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => δh z.1 (A.param i z.2)) (p,x))
    (hδg : ContDiffAt ℝ ∞ δg p) :
    ContDiffAt ℝ ∞ (fun z : Point n × Vec l => deriv (fun t => P.tripleVariationPath δh δg t z.1 (A.param i z.2)) 0) (p,x) := by
  let f (z : Point n × Vec l) (t : ℝ) := P.tripleVariationPath δh δg t z.1 (A.param i z.2)
  have h := P.contDiffAt_tripleVariationPath δh δg hU hmodel i hp hx hb hδh hδg
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) ((p,x),0) := h
  have hd : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (f z) 0) (p,x) :=
    hf.fderiv (g := fun _ => (0:ℝ)) contDiffAt_const (by simp)
  exact hd.clm_apply (contDiffAt_const (c := (1:ℝ)))

end SimonPhysicalSlice

end Schauder.Analyticity
