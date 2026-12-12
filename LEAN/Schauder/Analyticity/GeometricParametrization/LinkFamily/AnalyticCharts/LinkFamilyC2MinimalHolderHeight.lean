import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2MinimalGraphInteriorHolder
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkNormalHolderChartSpaces
import Mathlib.Algebra.Order.Field.Pi
import TauCeti.Topology.MetricSpace.Holder

/-! # Hölder heights for small C² minimal graphs on a finite chart cover -/

namespace Schauder.Analyticity

open Metric Set TauCeti
open scoped NNReal Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- A small first jet on a compact subset of a chart gives a Hölder Hessian
on the entire compact set, including its boundary. -/
theorem exists_c2MinimalLinkGraph_holder_hessian_on_compact
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : NormalSection Γ), isC2MinimalLinkGraph A v →
      let u := fun x => (v (A.param i x)).val
      (∀ x ∈ K, ‖u x‖ < δ ∧ ‖fderiv ℝ u x‖ < δ) →
      ∀ {α : ℝ≥0}, 0 < α → α < 1 →
        ∃ H : ℝ≥0, HolderOnWith H α (iteratedFDeriv ℝ 2 u) K := by
  obtain ⟨T, hT, hKT, hTU⟩ := exists_compact_between hK (A.param i).open_source hsub
  obtain ⟨δ, hδ, h⟩ :=
    exists_c2MinimalLinkGraph_interior_holder_hessian_on_compact_subset A hmin i hT hTU
  refine ⟨δ, hδ, ?_⟩
  intro v hv u hsmall α hα hα1
  have hlocal (x : Vec l) (hx : x ∈ K) : ∃ r > 0, ∃ H : ℝ≥0,
      HolderOnWith H α (iteratedFDeriv ℝ 2 u) (ball x r) := by
    have hu : ContDiffAt ℝ 2 u x :=
      ((hv.2.2 i).1).contDiffAt ((A.param i).open_source.mem_nhds (hsub hx))
    have hnear : {y | y ∈ T ∧ ‖u y‖ < δ ∧ ‖fderiv ℝ u y‖ < δ} ∈ 𝓝 x :=
      Filter.inter_mem (mem_interior_iff_mem_nhds.mp (hKT hx))
        ((hu.continuousAt.norm.tendsto.eventually_lt_const (hsmall x hx).1).and
          ((hu.continuousAt_fderiv (by norm_num)).norm.tendsto.eventually_lt_const (hsmall x hx).2))
    obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnear
    have hR3 : 0 < R / 3 := by positivity
    obtain ⟨H, hH⟩ := h (isCompact_closedBall x R) (fun y hy => (hball hy).1)
      v hv (fun y hy => (hball hy).2) x (R / 3) hR3
      ((ball_subset_ball (by linarith : 3 * (R / 3) ≤ R)).trans ball_subset_closedBall) hα hα1
    exact ⟨R / 3, hR3, H, hH.mono ball_subset_closedBall⟩
  obtain ⟨ε, hε, H, _, hH, _⟩ := hK.exists_holderOnWith_thickening_and_norm_le hlocal
  exact ⟨H, hH.mono (self_subset_thickening hε K)⟩

/-- Every sufficiently C²-small minimal normal section represents a compatible
Hölder height on the full doubled chart balls. The threshold depends only on
the reference atlas and cover and works for every exponent strictly between
zero and one. -/
theorem exists_c2MinimalLinkGraph_holderHeight
    (C : AnnularChartCover A) (hmin : is_minimal_spherical_link A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : NormalSection Γ), isC2MinimalLinkGraph A v →
      ∀ η : ℝ, 0 < η → η < δ →
      (∀ (j : Fin C.count) (m : Fin 3), ∀ q ∈ closedBall (C.center j) (2 * C.radius j),
        ‖iteratedFDeriv ℝ (m : ℕ) (fun p => (v (A.param (C.index j) p)).val) q‖ < η) →
      ∀ {α : ℝ≥0}, 0 < α → α < 1 → ∃ V : linkNormalHolderHeightSpace C α,
        ∀ j (p : C.heightChartOpens j), V.val j p = (v (A.param (C.index j) p)).val := by
  classical
  let K (j : Fin C.count) := closedBall (C.center j) (2 * C.radius j)
  choose δ hδ h using fun j : Fin C.count =>
    exists_c2MinimalLinkGraph_holder_hessian_on_compact A hmin (C.index j)
      (isCompact_closedBall (C.center j) (2 * C.radius j)) (C.good j).2
  obtain ⟨ε, hε, hεδ⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) hδ
  refine ⟨ε, hε, ?_⟩
  intro v hv η _ hηε hsmall α hα hα1
  let u (j : Fin C.count) (p : Vec l) := (v (A.param (C.index j) p)).val
  have hsub (j : Fin C.count) : (C.heightChartOpens j : Set (Vec l)) ⊆ K j :=
    ball_subset_closedBall
  have hC (j : Fin C.count) : ContDiffOn ℝ 2 (u j) (C.heightChartOpens j) :=
    ((hv.2.2 (C.index j)).1).mono ((hsub j).trans (C.good j).2)
  have hbdd (j : Fin C.count) (m : ℕ) (hm : m ≤ 2) :
      ∃ B, ∀ x : C.heightChartOpens j, ‖iteratedFDeriv ℝ m (u j) x‖ ≤ B :=
    ⟨η, fun x => (hsmall j ⟨m, by omega⟩ x (hsub j x.property)).le⟩
  have hholder (j : Fin C.count) :
      MemHolder α fun x : C.heightChartOpens j => iteratedFDeriv ℝ 2 (u j) x := by
    have hη : η < δ j := hηε.trans (by simpa only [zero_add] using hεδ j)
    obtain ⟨H, hH⟩ := h j v hv (fun q hq => by
      constructor
      · simpa only [Fin.val_zero, norm_iteratedFDeriv_zero] using (hsmall j 0 q hq).trans hη
      · simpa only [Fin.val_one, norm_iteratedFDeriv_one] using (hsmall j 1 q hq).trans hη) hα hα1
    exact (hH.mono (hsub j)).holderWith.memHolder
  let V : LinkHolderChartHeights C α := fun j =>
    CkHolderSpaceOn.ofContDiffOn (u j) (hC j) (hbdd j) (hholder j)
  have hV (j : Fin C.count) (p : C.heightChartOpens j) :
      V j p = (v (A.param (C.index j) p)).val :=
    CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _ _
  refine ⟨⟨V, ?_⟩, hV⟩
  change (∀ j (p : C.heightChartOpens j), V j p ∈ sphericalNormalFiber Γ (A.param (C.index j) p)) ∧
    ∀ i (p : C.heightChartOpens i) j (q : C.heightChartOpens j),
      A.param (C.index i) p = A.param (C.index j) q → V i p = V j q
  constructor
  · intro j p
    rw [hV]
    exact (v (A.param (C.index j) p)).property
  · intro i p j q hp
    rw [hV, hV, hp]

end

end Schauder.Analyticity
