import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonEmbeddedSupportChart
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAmbientVariationLocal

/-! # Ambient realizations of compactly supported Simon chart variations -/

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

set_option cleanup.letToHave false in
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
/-- A smooth physical chart velocity with compact relative support in an open
subchart is the pullback of a smooth compactly supported ambient field, with
matching spatial differential throughout the original chart. -/
theorem exists_ambientVariation (h : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) (i : Fin A.count)
    {V : Vec (k+n) → Vec (d+n)} {K B : Set (Vec (k+n))}
    (hV : ContDiffOn ℝ ∞ V (simonEuclideanChartSource A n τ hk i))
    (hK : IsCompact K) (hs : tsupport V ∩ simonEuclideanChartSource A n τ hk i ⊆ K)
    (hKB : K ⊆ B) (hB : IsOpen B) (hBs : B ⊆ simonEuclideanChartSource A n τ hk i) :
    let f := P.euclideanLinkChart hk i
    let Ω := simonEuclideanChartSource A n τ hk i
    ∃ X : Vec (d+n) → Vec (d+n), ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      EqOn (X ∘ f) V Ω ∧ (weight M).support ∩ tsupport X ⊆ f '' B ∧
      ∀ a ∈ Ω, (fderiv ℝ X (f a)).comp (fderiv ℝ f a) = fderiv ℝ V a := by
  intro f Ω
  let e := P.euclideanSupportChart hk p₀ i (h.isOpenEmbedding_supportParametrization hk)
  obtain ⟨hΩ,hopen,heq,_,hsm,hrank⟩ := h.euclideanSupportChart_properties hk p₀ i
  change e.source = Ω at hΩ
  change ContDiffOn ℝ ∞ V Ω at hV
  change tsupport V ∩ Ω ⊆ K at hs
  change B ⊆ Ω at hBs
  let g := fun z => (e z).val
  change EqOn g f Ω at heq
  have hgf (a) (ha : a ∈ Ω) : fderiv ℝ g a = fderiv ℝ f a :=
    (heq.eventuallyEq_of_mem (hopen.mem_nhds ha)).fderiv_eq
  have hG : ContDiffOn ℝ ∞ g e.source := hΩ ▸ hsm.congr heq
  have hi (a) (ha : a ∈ e.source) : Function.Injective (fderiv ℝ g a) := by
    rw [hΩ] at ha
    rw [hgf a ha]
    exact (hrank a ha).1
  obtain ⟨X,hX,hc,ha,hl,hder⟩ := exists_smooth_ambient_variation_on_subchart e hG hi
    (hΩ ▸ hV) hK (hΩ ▸ hs) hKB hB (hΩ ▸ hBs)
  refine ⟨X,hX,hc,fun z hz => ?_,?_,fun z hz => ?_⟩
  · change X (f z) = V z
    rw [← heq hz]
    exact ha (hΩ ▸ hz)
  · exact hl.trans (heq.mono hBs).image_eq.subset
  · rw [← heq hz, ← hgf z hz]
    exact hder z (hΩ ▸ hz)

end Schauder.Analyticity.SimonPhysicalSlice.EmbeddedRegularSlice
