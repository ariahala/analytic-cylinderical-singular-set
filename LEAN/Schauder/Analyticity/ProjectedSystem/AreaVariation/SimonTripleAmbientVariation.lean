import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonGlobalAmbientVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTripleVariationVelocity

/-! # Simultaneous ambient realization of the three physical slice variations -/

namespace Schauder.Analyticity.SimonPhysicalSlice.EmbeddedRegularSlice

open Set Filter Metric
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

/-- Smooth compactly based variations of height, translation and link label
give a single smooth ambient test field realizing the derivative of the actual
reconstructed path over the entire link. -/
theorem exists_tripleAmbientVariation (h : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
    (δh : Point n → C(Γ,Vec d)) (δg : Point n → Vec d × ↥(linkDegreeOneSubspace A k))
    (hδh : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun w : Point n × Vec l => δh w.1 (A.param i w.2))
      ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source))
    (hδg : ContDiffOn ℝ ∞ δg (Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ))
    {K : Set (SimonAnnularCenter n τ)} (hK : IsCompact K)
    (hsupp : ∀ p : SimonAnnularCenter n τ, p ∉ K → δg p.val = 0 ∧ δh p.val = 0)
    {B : Set (SimonAnnularCenter n τ × Γ)} (hB : IsOpen B) (hKB : K ×ˢ (univ : Set Γ) ⊆ B)
    {W : Set (Vec (d+n))} (hW : IsOpen W) (hKW : P.ambientParametrization '' (K ×ˢ (univ : Set Γ)) ⊆ W) :
    ∃ X : Vec (d+n) → Vec (d+n), ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      (∀ z : SimonAnnularCenter n τ × Γ,
        X (P.ambientParametrization z) = P.tripleVariationVelocity δh δg z.1.val z.2 ∧
        HasDerivAt (fun t => P.tripleVariationPath δh δg t z.1.val z.2) (X (P.ambientParametrization z)) 0) ∧
      tsupport X ⊆ W ∧ (weight M).support ∩ tsupport X ⊆ P.ambientParametrization '' B := by
  let base := Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ
  have hop : IsOpen base := isOpen_Ioo.prod isOpen_ball
  let V := P.tripleVariationVelocity δh δg
  have hV (i : Fin A.count) :
      ContDiffOn ℝ ∞ (fun w : Point n × Vec l => V w.1 (A.param i w.2)) (base ×ˢ (A.param i).source) := by
    intro z hz
    have hnear := (hop.prod (A.param i).open_source).mem_nhds hz
    have hj := P.contDiffAt_tripleVariationVelocity δh δg hU hgeom i
      (simonBase_subset_iUnion_physicalAnnularBaseBall τ hz.1) hz.2 (hb ⟨z.1,hz.1⟩)
      ((hδh i).contDiffAt hnear) (hδg.contDiffAt (hop.mem_nhds hz.1))
    apply hj.contDiffWithinAt.congr_of_eventuallyEq _ _
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (P.hasDerivAt_tripleVariationPath δh δg hU hgeom w.1 (hb ⟨w.1,hw.1⟩) (A.param i w.2)).deriv.symm
    · exact (P.hasDerivAt_tripleVariationPath δh δg hU hgeom z.1 (hb ⟨z.1,hz.1⟩) (A.param i z.2)).deriv.symm
  have hprod : IsCompact (K ×ˢ (univ : Set Γ)) := hK.prod isCompact_univ
  let Q := fun z : SimonAnnularCenter n τ × Γ => V z.1.val z.2
  have hvel : tsupport Q ⊆ K ×ˢ univ := by
    apply closure_minimal _ hprod.isClosed
    intro z hz
    refine ⟨?_,mem_univ _⟩
    by_contra hp
    obtain ⟨h₁,h₂⟩ := hsupp z.1 hp
    apply hz
    simp [Q,V,tripleVariationVelocity,h₁,h₂]
  obtain ⟨X,hX,hc,heq,hXW,hXS⟩ := h.exists_globalAmbientVariation hk V hV
    (hprod.of_isClosed_subset (isClosed_tsupport _) hvel) hB (hvel.trans hKB) hW
    ((image_mono hvel).trans hKW)
  refine ⟨X,hX,hc,fun z => ⟨heq z,?_⟩,hXW,hXS⟩
  rw [heq z]
  exact P.hasDerivAt_tripleVariationPath δh δg hU hgeom z.1.val (hb z.1) z.2

end Schauder.Analyticity.SimonPhysicalSlice.EmbeddedRegularSlice
