import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonRegularImageOpen

/-! # Euclidean support charts for the embedded physical Simon slice -/

namespace Schauder.Analyticity

open Metric Set Filter
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- Euclidean source coordinates in radial, axial and angular order. Successive
coordinate splittings preserve the underlying Euclidean coordinate vectors. -/
noncomputable def simonEuclideanChartCoords (n : ℕ) (hk : k = l+1) :
    Vec (k+n) ≃L[ℝ] Point n × Vec l := by
  rw [show k+n = (1+n)+l by omega]
  let r₁ : Vec 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let b := (splitCoords 1 n).trans (r₁.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n)))
  exact (splitCoords (1+n) l).trans (b.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec l)))

private noncomputable def simonBaseOpens (n : ℕ) (τ : ℝ) : TopologicalSpace.Opens (Point n) :=
  ⟨Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ, isOpen_Ioo.prod isOpen_ball⟩

private noncomputable def simonBaseChart (p₀ : SimonAnnularCenter n τ) :
    OpenPartialHomeomorph (Point n) (SimonAnnularCenter n τ) :=
  ((simonBaseOpens n τ).openPartialHomeomorphSubtypeCoe ⟨p₀⟩).symm

private theorem simonBaseChart_source (p₀ : SimonAnnularCenter n τ) :
    (simonBaseChart p₀).source = Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ := by
  exact (simonBaseOpens n τ).openPartialHomeomorphSubtypeCoe_target ⟨p₀⟩

private theorem simonBaseChart_val (p₀ : SimonAnnularCenter n τ) {z : Point n}
    (hz : z ∈ (simonBaseChart p₀).source) : ((simonBaseChart p₀) z).val = z :=
  ((simonBaseOpens n τ).openPartialHomeomorphSubtypeCoe ⟨p₀⟩).right_inv hz

/-- The domain of a physical link chart, reindexed in the Euclidean source. -/
noncomputable def simonEuclideanChartSource (A : LinkAtlas l Γ) (n : ℕ) (τ : ℝ)
    (hk : k = l+1) (i : Fin A.count) : Set (Vec (k+n)) :=
  simonEuclideanChartCoords n hk ⁻¹'
    ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source)

omit [CompactSpace Γ] in
theorem isOpen_simonEuclideanChartSource (A : LinkAtlas l Γ) (n : ℕ) (τ : ℝ)
    (hk : k = l+1) (i : Fin A.count) : IsOpen (simonEuclideanChartSource A n τ hk i) :=
  ((isOpen_Ioo.prod isOpen_ball).prod (A.param i).open_source).preimage
    (simonEuclideanChartCoords n hk).continuous

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The actual physical parametrization, with Euclidean source and target. -/
noncomputable def euclideanLinkChart (hk : k = l+1) (i : Fin A.count) :
    Vec (k+n) → Vec (d+n) := P.ambientLinkChart i ∘ simonEuclideanChartCoords n hk

/-- Partial homeomorphism onto a relatively open subset of the whole support.
The reference center witnesses that the base is nonempty. -/
noncomputable def euclideanSupportChart (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    (i : Fin A.count) (hopen : Topology.IsOpenEmbedding P.supportParametrization) :
    OpenPartialHomeomorph (Vec (k+n)) (weight M).support := by
  let _ : Nonempty (SimonAnnularCenter n τ × Γ) := ⟨(p₀, A.param i 0)⟩
  exact ((simonEuclideanChartCoords n hk).toHomeomorph.toOpenPartialHomeomorph.trans
    ((simonBaseChart p₀).prod (A.param i))).trans
    (hopen.toOpenPartialHomeomorph P.supportParametrization)

theorem euclideanSupportChart_source (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    (i : Fin A.count) (hopen : Topology.IsOpenEmbedding P.supportParametrization) :
    (P.euclideanSupportChart hk p₀ i hopen).source = simonEuclideanChartSource A n τ hk i := by
  simp [euclideanSupportChart, simonBaseChart_source, simonEuclideanChartSource]

/-- On its source the topological chart is the reconstructed physical map. -/
theorem euclideanSupportChart_eqOn (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    (i : Fin A.count) (hopen : Topology.IsOpenEmbedding P.supportParametrization) :
    EqOn (fun z => (P.euclideanSupportChart hk p₀ i hopen z).val)
      (P.euclideanLinkChart hk i) (simonEuclideanChartSource A n τ hk i) := by
  intro z hz
  let y := simonEuclideanChartCoords n hk z
  have hy : y.1 ∈ (simonBaseChart p₀).source := by rw [simonBaseChart_source]; exact hz.1
  change (splitCoords d n).symm (simonSlicePoint v P.height P.gauge ((simonBaseChart p₀) y.1).val
      (A.param i y.2)) = (splitCoords d n).symm (simonSlicePoint v P.height P.gauge y.1 (A.param i y.2))
  rw [simonBaseChart_val p₀ hy]

/-- The ambient Euclidean physical map is injective on the stated source. -/
theorem injOn_euclideanLinkChart (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    (i : Fin A.count) (hopen : Topology.IsOpenEmbedding P.supportParametrization) :
    InjOn (P.euclideanLinkChart hk i) (simonEuclideanChartSource A n τ hk i) := by
  let e := P.euclideanSupportChart hk p₀ i hopen
  have h := Subtype.val_injective.injOn.comp e.injOn (mapsTo_univ _ _)
  rw [P.euclideanSupportChart_source hk p₀ i hopen] at h
  exact h.congr (P.euclideanSupportChart_eqOn hk p₀ i hopen)

/-- The smoothness and rank of the chart are unchanged by either Euclidean
coordinate equivalence. -/
theorem euclideanLinkChart_smooth_fullRank (hk : k = l+1) (i : Fin A.count)
    (hImm : ∀ p : SimonAnnularCenter n τ, ∀ x ∈ (A.param i).source,
      let F := fun z : Point n × Vec l => simonSlicePoint v P.height P.gauge z.1 (A.param i z.2)
      ContDiffAt ℝ ∞ F (p.val,x) ∧ Function.Injective (fderiv ℝ F (p.val,x)))
    {z : Vec (k+n)} (hz : z ∈ simonEuclideanChartSource A n τ hk i) :
    ContDiffAt ℝ ∞ (P.euclideanLinkChart hk i) z ∧
      Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i) z) := by
  let T := simonEuclideanChartCoords n hk
  let Ξ := (splitCoords d n).symm
  let F := fun w : Point n × Vec l => simonSlicePoint v P.height P.gauge w.1 (A.param i w.2)
  have h := hImm ⟨(T z).1,hz.1⟩ (T z).2 hz.2
  change ContDiffAt ℝ ∞ F (T z) ∧ Function.Injective (fderiv ℝ F (T z)) at h
  change ContDiffAt ℝ ∞ ((Ξ ∘ F) ∘ T) z ∧ Function.Injective (fderiv ℝ ((Ξ ∘ F) ∘ T) z)
  refine ⟨(Ξ.contDiff.contDiffAt.comp _ h.1).comp _ T.contDiff.contDiffAt,?_⟩
  rw [T.comp_right_fderiv, Ξ.comp_fderiv]
  exact (Ξ.injective.comp h.2).comp T.injective

/-- The neighborhood identity concerns the entire ambient support near the
image point. -/
theorem map_nhds_euclideanLinkChart (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    (i : Fin A.count) (hopen : Topology.IsOpenEmbedding P.supportParametrization)
    {z : Vec (k+n)} (hz : z ∈ simonEuclideanChartSource A n τ hk i) :
    map (P.euclideanLinkChart hk i) (𝓝 z) = 𝓝[(weight M).support] (P.euclideanLinkChart hk i z) := by
  let e := P.euclideanSupportChart hk p₀ i hopen
  have hez : z ∈ e.source := by rw [P.euclideanSupportChart_source]; exact hz
  have heq := P.euclideanSupportChart_eqOn hk p₀ i hopen
  have hevent := heq.eventuallyEq_of_mem ((isOpen_simonEuclideanChartSource A n τ hk i).mem_nhds hz)
  rw [← Filter.map_congr hevent, ← heq hz]
  change map (Subtype.val ∘ e) (𝓝 z) = _
  rw [← Filter.map_map, e.map_nhds_eq hez, map_nhds_subtype_val]

end SimonPhysicalSlice

end Schauder.Analyticity
