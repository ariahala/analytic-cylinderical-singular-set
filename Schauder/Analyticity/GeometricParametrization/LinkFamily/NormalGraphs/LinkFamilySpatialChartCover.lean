import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightSection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMinimalGraphAtlas

/-! # Spatial regularity of a normal height on a finite chart cover -/

namespace Schauder.Analyticity

open Set Metric
open scoped NNReal Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- Local spatial regularity on the covering balls passes to the full atlas
and to the charts of the normalized spherical graph. -/
theorem AnnularChartCover.contDiffOn_height_and_graphChart_of_cover
    (C : AnnularChartCover A) {v : NormalSection Γ}
    (hunit : range (linkDirection v) ⊆ sphere (0 : Vec d) 1) (m : ℕ)
    (h : ∀ j, ContDiffOn ℝ m (fun q => (v (A.param (C.index j) q)).val)
      (ball (C.center j) (C.radius j))) (i : Fin A.count) :
    ContDiffOn ℝ m (fun q => (v (A.param i q)).val) (A.param i).source ∧
    ContDiffOn ℝ m (fun q => (linkNormalGraphChart A v i q).val) (A.param i).source := by
  have hu (p : Vec l) (hp : p ∈ (A.param i).source) :
      ContDiffAt ℝ m (fun q => (v (A.param i q)).val) p := by
    obtain ⟨j, q, hq, hpoint⟩ := C.covers (A.param i p)
    have hsrc : q ∈ (A.param (C.index j)).source :=
      (C.good j).2 (closedBall_subset_closedBall (by linarith only [(C.good j).1]) (ball_subset_closedBall hq))
    exact contDiffAt_height_on_overlap A v hp hsrc hpoint ((h j).contDiffAt (isOpen_ball.mem_nhds hq))
  exact ⟨fun p hp => (hu p hp).contDiffWithinAt, fun p hp =>
    (contDiffAt_graphChart_of_height A v hunit hp m (hu p hp)).contDiffWithinAt⟩

/-- The norm of a compatible Hölder height controls its physical first jet
at every point of every enlarged chart ball. -/
theorem norm_firstJet_holderHeightSection_le (C : AnnularChartCover A)
    (W : linkNormalHolderHeightSpace C α) (j : Fin C.count) (p : C.heightChartOpens j) :
    let u := fun q => (holderHeightSection C W (A.param (C.index j) q)).val
    ‖u p‖ ≤ ‖W‖ ∧ ‖fderiv ℝ u p‖ ≤ ‖W‖ := by
  intro u
  have hrep := holderHeightSection_apply C W j
  have hj : ‖W.val j‖ ≤ ‖W‖ := norm_le_pi_norm _ j
  constructor
  · calc
      ‖u p‖ = ‖W.val j p‖ := congrArg norm (hrep p)
      _ ≤ ‖W.val j‖ := (W.val j).norm_apply_le p
      _ ≤ ‖W‖ := hj
  · have hD := (W.val j).norm_iteratedFDeriv_apply_le (g := u) hrep (i := 1) (by decide) p
    exact (by simpa only [norm_iteratedFDeriv_one] using hD : ‖fderiv ℝ u p‖ ≤ ‖W.val j‖).trans hj

/-- Thresholds for regularity on the individual chart cores give a single
height norm threshold for regularity throughout the atlas. -/
theorem AnnularChartCover.exists_spatial_regularity_radius
    (C : AnnularChartCover A) (m : ℕ)
    (hlocal : ∀ j, ∃ δ : ℝ, 0 < δ ∧ ∀ v : NormalSection Γ, isC2MinimalLinkGraph A v →
      let u := fun p => (v (A.param (C.index j) p)).val
      (∀ p ∈ closedBall (C.center j) (C.radius j), ‖u p‖ < δ ∧ ‖fderiv ℝ u p‖ < δ) →
      ContDiffOn ℝ m u (ball (C.center j) (C.radius j))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : linkNormalHolderHeightSpace C α,
      ‖W‖ < ε → isC2MinimalLinkGraph A (holderHeightSection C W) →
      ∀ i, ContDiffOn ℝ m (fun q => (holderHeightSection C W (A.param i q)).val) (A.param i).source ∧
        ContDiffOn ℝ m (fun q => (linkNormalGraphChart A (holderHeightSection C W) i q).val)
          (A.param i).source := by
  choose δ hδ h using hlocal
  obtain ⟨ε, hε, hεδ⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) hδ
  refine ⟨ε, hε, fun W hW hv => C.contDiffOn_height_and_graphChart_of_cover hv.2.1 m ?_⟩
  intro j
  apply h j _ hv
  intro p hp
  have hp' : p ∈ (C.heightChartOpens j : Set (Vec l)) :=
    closedBall_subset_ball (by linarith only [(C.good j).1]) hp
  have hjet := norm_firstJet_holderHeightSection_le C W j ⟨p, hp'⟩
  have hlt : ‖W‖ < δ j := hW.trans (by simpa using hεδ j)
  exact ⟨hjet.1.trans_lt hlt, hjet.2.trans_lt hlt⟩

end Schauder.Analyticity
