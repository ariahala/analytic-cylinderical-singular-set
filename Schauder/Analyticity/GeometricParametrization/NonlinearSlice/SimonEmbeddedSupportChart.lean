import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonEuclideanSupportChart
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonEmbeddedInitialSlice

/-! # The Euclidean charts of the selected embedded physical slice -/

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

/-- The selected embedded Simon slice is an open embedding into the entire support. -/
theorem isOpenEmbedding_supportParametrization (h : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) : Topology.IsOpenEmbedding P.supportParametrization :=
  P.isOpenEmbedding_supportParametrization_of_immersion hk h.embedding h.smooth_immersion

/-- In Euclidean coordinates the nonlinear chart is a smooth full-rank embedding
onto a relatively open chart of the support. -/
theorem euclideanSupportChart_properties (h : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) (i : Fin A.count) :
    let e := P.euclideanSupportChart hk p₀ i (h.isOpenEmbedding_supportParametrization hk)
    let U := simonEuclideanChartSource A n τ hk i
    let f := P.euclideanLinkChart hk i
    e.source = U ∧ IsOpen U ∧ EqOn (fun z => (e z).val) f U ∧ InjOn f U ∧
      ContDiffOn ℝ ∞ f U ∧ ∀ z ∈ U, Function.Injective (fderiv ℝ f z) ∧
        map f (𝓝 z) = 𝓝[(weight M).support] (f z) := by
  intro e U f
  let ho := h.isOpenEmbedding_supportParametrization hk
  have hs {z : Vec (k+n)} (hz : z ∈ U) := P.euclideanLinkChart_smooth_fullRank hk i (h.smooth_immersion i) hz
  exact ⟨P.euclideanSupportChart_source hk p₀ i ho,
    isOpen_simonEuclideanChartSource A n τ hk i,
    P.euclideanSupportChart_eqOn hk p₀ i ho, P.injOn_euclideanLinkChart hk p₀ i ho,
    fun z hz => (hs hz).1.contDiffWithinAt,
    fun z hz => ⟨(hs hz).2,P.map_nhds_euclideanLinkChart hk p₀ i ho hz⟩⟩

end Schauder.Analyticity.SimonPhysicalSlice.EmbeddedRegularSlice
