import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTripleAmbientVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTripleChartAreaVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactFirstVariation

/-! # Stationarity of the nonlinear physical three-field area -/

namespace Schauder.Analyticity.SimonPhysicalSlice.EmbeddedRegularSlice

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

variable (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1)
  {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
  (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v)
  (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
  (δh : Point n → C(Γ,Vec d)) (δg : Point n → Vec d × ↥(linkDegreeOneSubspace A k))
  (hδh : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun w : Point n × Vec l => δh w.1 (A.param i w.2))
    ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source))
  (hδg : ContDiffOn ℝ ∞ δg (Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ))

include E hU hgeom hb hδh hδg in
/-- The literal nonlinear area over a compactly contained base patch has
the derivative given by its complete physical chart velocity on every angular cell. -/
theorem hasDerivAt_sum_precompact_tripleVariationArea {B K : Set (Point n)}
    (hB : MeasurableSet B) (hBK : B ⊆ K) (hK : IsCompact K) (hKsub : K ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ) :
    HasDerivAt (fun t : ℝ => ∑ j, ∫ x in simonPrecompactIntegrationCell D hk B j,
      regularChartJacobian (fderiv ℝ (P.tripleVariationChart hk (D.index j) δh δg t) x))
      (∑ j, ∫ x in simonPrecompactIntegrationCell D hk B j,
        fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk (D.index j)) x)
          (fderiv ℝ (P.tripleVelocityChart hk (D.index j) δh δg) x)) 0 := by
  apply HasDerivAt.fun_sum
  intro j _
  obtain ⟨T,hT,hCT,hTΩ⟩ := exists_compact_simonPrecompactIntegrationCell_subset D hk hBK hK hKsub j
  exact E.hasDerivAt_integral_tripleVariationChart P hk (D.index j) δh δg hU hgeom hb
    (hδh (D.index j)) hδg (measurableSet_simonPrecompactIntegrationCell D hk hB j) hCT hT hTΩ

include E hU hgeom hb hδh hδg in
/-- A stationary multiplicity-one physical slice has vanishing first derivative
of its actual nonlinear area under simultaneous variations of its height,
translation, and link label supported in the interior of the base patch. -/
theorem hasDerivAt_sum_precompact_tripleVariationArea_zero (hM : IsMultiplicityOneStationary (k+n) M)
    (p₀ : SimonAnnularCenter n τ) {B K : Set (Point n)}
    (hB : IsOpen B) (hBK : B ⊆ K) (hK : IsCompact K) (hKsub : K ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    {C₀ : Set (SimonAnnularCenter n τ)} (hC : IsCompact C₀) (hCB : ∀ p ∈ C₀, p.val ∈ B)
    (hsupp : ∀ p : SimonAnnularCenter n τ, p ∉ C₀ → δg p.val = 0 ∧ δh p.val = 0) :
    HasDerivAt (fun t : ℝ => ∑ j, ∫ x in simonPrecompactIntegrationCell D hk B j,
      regularChartJacobian (fderiv ℝ (P.tripleVariationChart hk (D.index j) δh δg t) x)) 0 0 := by
  let B' := (Subtype.val ⁻¹' B : Set (SimonAnnularCenter n τ)) ×ˢ (univ : Set Γ)
  have hB' : IsOpen B' := (hB.preimage continuous_subtype_val).prod isOpen_univ
  have hCB' : C₀ ×ˢ (univ : Set Γ) ⊆ B' := fun z hz => ⟨hCB z.1 hz.1,hz.2⟩
  obtain ⟨X,hX,hc,heq,_,hs⟩ := E.exists_tripleAmbientVariation hk hU hgeom hb δh δg hδh hδg
    hC hsupp hB' hCB' isOpen_univ (subset_univ _)
  have hmatch (i : Fin A.count) : EqOn (X ∘ P.euclideanLinkChart hk i)
      (P.tripleVelocityChart hk i δh δg) (simonEuclideanChartSource A n τ hk i) := by
    intro x hx
    let w := simonEuclideanChartCoords n hk x
    exact (heq (⟨w.1,hx.1⟩,A.param i w.2)).1
  have hloc : regularSet (k+n) (weight M).support ∩ tsupport X ⊆ P.ambientPatch B :=
    fun z hz => hs ⟨hz.1.choose,hz.2⟩
  exact (E.hasDerivAt_sum_precompact_tripleVariationArea hk hU hgeom hb δh δg hδh hδg
    hB.measurableSet hBK hK hKsub).congr_deriv
    (E.sum_precompactChartVariations_eq_zero hM hk p₀ hB.measurableSet (hBK.trans hKsub)
      (fun i => P.tripleVelocityChart hk i δh δg) X (hX.of_le (by simp)) hc hmatch hloc)

end Schauder.Analyticity.SimonPhysicalSlice.EmbeddedRegularSlice
