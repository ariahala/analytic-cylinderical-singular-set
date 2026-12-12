import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAreaFormula
import Schauder.Geometry.Link.Sobolev.LinkChartFrameEnergy

/-! # The reference link volume as normalized Hausdorff area -/

namespace Schauder.Analyticity

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The induced Riemannian volume on the abstract link is exactly the
pullback of normalized ambient Hausdorff measure along the inclusion. -/
theorem riemannianVolume_eq_comap_hausdorffArea (A : LinkAtlas l Γ) :
    A.riemannianVolume = (hausdorffArea l).comap (Subtype.val : Γ → Vec d) := by
  let μ := (hausdorffArea l).comap (Subtype.val : Γ → Vec d)
  have hlocal (p : Γ) : ∃ U ∈ 𝓝 p, ∀ T : Set Γ, MeasurableSet T → T ⊆ U →
      A.riemannianVolume T = μ T := by
    obtain ⟨i,hpi⟩ := A.covers p
    let e := A.param i
    refine ⟨e.target,e.open_target.mem_nhds hpi,?_⟩
    intro T hT hTU
    let B := (e ⁻¹' T) ∩ e.source
    have hB : MeasurableSet B := e.continuousOn.measurableSet_preimage_inter e.open_source.measurableSet hT
    have hBs : B ⊆ e.source := inter_subset_right
    have heB : e '' B = T := by
      ext θ
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx.1
      · intro hθ
        have ht := hTU hθ
        refine ⟨e.symm θ,⟨?_,e.map_target ht⟩,e.right_inv ht⟩
        change e (e.symm θ) ∈ T
        rwa [e.right_inv ht]
    have hvol := A.setLIntegral_riemannianVolume_param_image (i := i) hB hBs (fun _ => 1)
    have hg : InjOn (fun a => (e a).val) e.source :=
      Subtype.val_injective.injOn.comp e.injOn (mapsTo_univ _ _)
    have harea := hausdorffArea_image_eq_lintegral_regularChartJacobian e.open_source
      (A.smooth_param i 1) hg (A.regular_param i) hB hBs
    have hemb := MeasurableEmbedding.subtype_coe A.compact_link.isClosed.measurableSet
    change A.riemannianVolume T = (hausdorffArea l).comap (Subtype.val : Γ → Vec d) T
    rw [hemb.comap_apply,← heB,image_image]
    change A.riemannianVolume (e '' B) = hausdorffArea l ((fun a => (e a).val) '' B)
    rw [harea]
    simpa only [setLIntegral_one,mul_one,regularChartJacobian,Matrix.gram,linkChartMetric,
      linkChartVector,chartPartial,e] using! hvol
  ext T hT
  apply le_antisymm
  · apply measure_le_of_local_measurableSet_le (Ω := univ) _ hT (subset_univ _)
    intro p _
    obtain ⟨U,hU,h⟩ := hlocal p
    exact ⟨U,hU,fun B hB hBU => (h B hB hBU).le⟩
  · apply measure_le_of_local_measurableSet_le (Ω := univ) _ hT (subset_univ _)
    intro p _
    obtain ⟨U,hU,h⟩ := hlocal p
    exact ⟨U,hU,fun B hB hBU => (h B hB hBU).ge⟩

/-- In ambient coordinates the link's induced volume is normalized Hausdorff
area restricted to the actual embedded link. -/
theorem map_riemannianVolume_eq_hausdorffArea_restrict (A : LinkAtlas l Γ) :
    A.riemannianVolume.map (Subtype.val : Γ → Vec d) = (hausdorffArea l).restrict Γ := by
  rw [riemannianVolume_eq_comap_hausdorffArea, map_comap_subtype_coe A.compact_link.isClosed.measurableSet]

open private LinkAtlas.iUnion_image_integrationCell LinkAtlas.measurableSet_image_integrationCell
  LinkAtlas.pairwiseDisjoint_image_integrationCell from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

/-- A nonnegative integral on the entire link is the sum of the integrals over
the disjoint coordinate cells with their induced metric densities. -/
theorem lintegral_link_eq_sum_chartCells (A : LinkAtlas l Γ) (f : Γ → ℝ≥0∞) :
    ∫⁻ θ, f θ ∂A.riemannianVolume =
      ∑ i, ∫⁻ x in A.integrationCell i, ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) x).det) *
        f (A.param i x) := by
  have h := lintegral_iUnion (LinkAtlas.measurableSet_image_integrationCell A)
    (LinkAtlas.pairwiseDisjoint_image_integrationCell A) f (μ := A.riemannianVolume)
  rw [LinkAtlas.iUnion_image_integrationCell A, Measure.restrict_univ,tsum_fintype] at h
  exact h.trans (Finset.sum_congr rfl fun i _ => A.setLIntegral_riemannianVolume_param_image
    (A.measurableSet_integrationCell i) (fun _ hx => hx.1) f)

/-- Each link point has a unique chart belonging to its integration cell. -/
private theorem existsUnique_integrationCell (A : LinkAtlas l Γ) (θ : Γ) :
    ∃! i, θ ∈ (A.param i) '' A.integrationCell i := by
  have hu : θ ∈ ⋃ i, (A.param i) '' A.integrationCell i := by
    rw [LinkAtlas.iUnion_image_integrationCell A]; trivial
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  refine ⟨i,hi,fun j hj => ?_⟩
  by_contra h
  exact Set.disjoint_left.mp (LinkAtlas.pairwiseDisjoint_image_integrationCell A h) hj hi

/-- Express coordinate densities relative to the fixed Riemannian volume of
the link. The disjoint atlas cells specify a representative at every point. -/
noncomputable def relativeLinkAreaDensity (A : LinkAtlas l Γ) (J : Fin A.count → Vec l → ℝ) (θ : Γ) : ℝ :=
  let i := (existsUnique_integrationCell A θ).exists.choose
  let x := (A.param i).symm θ
  J i x / Real.sqrt (linkChartMetric (A.param i) x).det

theorem relativeLinkAreaDensity_param (A : LinkAtlas l Γ) (J : Fin A.count → Vec l → ℝ)
    {i : Fin A.count} {x : Vec l} (hx : x ∈ A.integrationCell i) :
    relativeLinkAreaDensity A J (A.param i x) = J i x / Real.sqrt (linkChartMetric (A.param i) x).det := by
  let θ := A.param i x
  have hui := existsUnique_integrationCell A θ
  have hi : hui.exists.choose = i := hui.unique hui.exists.choose_spec ⟨x,hx,rfl⟩
  unfold relativeLinkAreaDensity
  simp only [hi, (A.param i).left_inv hx.1]

/-- Integrating the metric-relative density recovers the sum of the raw
coordinate integrals of any family of real densities. -/
theorem lintegral_relativeLinkAreaDensity (A : LinkAtlas l Γ) (J : Fin A.count → Vec l → ℝ) :
    ∫⁻ θ, ENNReal.ofReal (relativeLinkAreaDensity A J θ) ∂A.riemannianVolume =
      ∑ i, ∫⁻ x in A.integrationCell i, ENNReal.ofReal (J i x) := by
  rw [lintegral_link_eq_sum_chartCells]
  apply Finset.sum_congr rfl
  intro i _
  apply setLIntegral_congr_fun (A.measurableSet_integrationCell i)
  intro x hx
  have hp := Real.sqrt_pos.mpr (A.posDef_chartMetric hx.1).det_pos
  dsimp only
  rw [relativeLinkAreaDensity_param A J hx, ← ENNReal.ofReal_mul hp.le,
    ]
  congr 1
  field_simp

end Schauder.Analyticity
