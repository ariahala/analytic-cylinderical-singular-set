import Schauder.Analyticity.Foundations.ModelCone.RegularImageOpen
import Schauder.Geometry.Link.Charts.LinkCharts
import Mathlib.Topology.Connected.LocallyConnected

/-! # Open maps and angular coverage between embedded links -/

namespace Schauder.Analyticity

open Set Filter Metric
open scoped Topology

variable {d D l : ℕ} {Γ : Set (Vec d)} {Δ : Set (Vec D)}

/-- A chartwise immersion between embedded links of the same dimension is
open into the target link. -/
theorem LinkAtlas.isOpenMap_of_chartwise_immersion (A : LinkAtlas l Γ) (B : LinkAtlas l Δ)
    (f : Γ → Δ) (hF : ∀ i p, p ∈ (A.param i).source →
      ContDiffAt ℝ 1 (fun u => (f (A.param i u)).val) p ∧
      Function.Injective (fderiv ℝ (fun u => (f (A.param i u)).val) p)) :
    IsOpenMap f := by
  rw [isOpenMap_iff_nhds_le]
  intro x
  obtain ⟨i,hi⟩ := A.covers x
  obtain ⟨j,hj⟩ := B.covers (f x)
  let e := A.param i
  let p := e.symm x
  have hp : p ∈ e.source := e.map_target hi
  have hep : e p = x := e.right_inv hi
  have hreg : (f (e p)).val ∈ regularSet l Δ := by
    rw [hep]
    exact ⟨(f x).property, B.param j, hj, B.smooth_param j, B.regular_param j⟩
  have hmap := map_nhds_eq_nhdsWithin_of_fullRank (show Module.finrank ℝ (Vec l) = l by simp [Vec])
    (hF i p hp).1 (hF i p hp).2 (Eventually.of_forall fun u => (f (e u)).property) hreg
  have heMap : Filter.map e (𝓝 p) = 𝓝 x := by rw [e.map_nhds_eq hp,hep]
  have ht : Filter.map f (𝓝 x) = 𝓝 (f x) := by
    apply Filter.map_injective Subtype.val_injective
    rw [map_map, ← heMap, map_map, map_nhds_subtype_val, ← hep]
    exact hmap
  exact ht.ge

private theorem LinkAtlas.locallyConnected (A : LinkAtlas l Γ) : LocallyConnectedSpace Γ := by
  refine locallyConnectedSpace_iff_connected_subsets.mpr ?_
  intro x U hU
  obtain ⟨i,hi⟩ := A.covers x
  let e := A.param i
  let p := e.symm x
  have hp : p ∈ e.source := e.map_target hi
  have he : e p = x := e.right_inv hi
  have hpre : e ⁻¹' U ∈ 𝓝 p := e.continuousAt hp (he.symm ▸ hU)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds hp) hpre)
  have hsrc : ball p r ⊆ e.source := fun z hz => (hball hz).1
  refine ⟨e '' ball p r, ?_, ?_, ?_⟩
  · exact (e.isOpen_image_of_subset_source isOpen_ball hsrc).mem_nhds
      ⟨p,mem_ball_self hr,he⟩
  · exact (convex_ball p r).isPreconnected.image e (e.continuousOn.mono hsrc)
  · rintro _ ⟨z,hz,rfl⟩
    exact (hball hz).2

/-- An injective open self-map of a compact embedded link is surjective.
Each component maps onto a component and the induced map of the finite set of
components is injective. This also handles a disconnected link. -/
theorem LinkAtlas.surjective_of_continuous_injective_isOpenMap (A : LinkAtlas l Γ)
    (f : Γ → Γ) (hf : Continuous f) (hi : Function.Injective f) (ho : IsOpenMap f) :
    Function.Surjective f := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : LocallyConnectedSpace Γ := LinkAtlas.locallyConnected A
  have hcomp (x : Γ) : f '' connectedComponent x = connectedComponent (f x) := by
    apply (hf.image_connectedComponent_subset x).antisymm
    exact IsClopen.connectedComponent_subset
      ⟨(isClosed_connectedComponent.isCompact.image hf).isClosed, ho _ isOpen_connectedComponent⟩
      ⟨x,mem_connectedComponent,rfl⟩
  let μ : ConnectedComponents Γ → ConnectedComponents Γ := Quotient.map f (by
    intro x y he
    change connectedComponent x = connectedComponent y at he
    change connectedComponent (f x) = connectedComponent (f y)
    rw [← hcomp x,← hcomp y,he])
  have hμ (x : Γ) : μ (ConnectedComponents.mk x) = ConnectedComponents.mk (f x) := rfl
  have hiμ : Function.Injective μ := by
    intro a b hab
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe b
    rw [hμ,hμ] at hab
    have hm : f x ∈ connectedComponent (f y) := ConnectedComponents.coe_eq_coe'.mp hab
    rw [← hcomp y] at hm
    obtain ⟨z,hz,hzf⟩ := hm
    exact ConnectedComponents.coe_eq_coe'.mpr (hi hzf ▸ hz)
  intro y
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hiμ (ConnectedComponents.mk y)
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
  rw [hμ] at ha
  have hm : y ∈ connectedComponent (f x) := ConnectedComponents.coe_eq_coe'.mp ha.symm
  rw [← hcomp x] at hm
  obtain ⟨z,_,hz⟩ := hm
  exact ⟨z,hz⟩

end Schauder.Analyticity
