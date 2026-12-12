import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkChartHolderPrecomposition
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartSmoothElliptic
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderSpaces

/-! # Lifting locally Hölder derivatives to the global chart height -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti TopologicalSpace
open scoped NNReal ContDiff Topology

noncomputable section

/-- An ambient function represented on an open set by a Hölder jet has the
corresponding local Hölder regularity. -/
theorem HasLocalHolderJet.ofCkHolderSpaceOn {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {α : ℝ≥0}
    {Ω : Opens E} (f : CkHolderSpaceOn m α Ω F) {g : E → F} (hg : ∀ x : Ω, g x = f x) :
    HasLocalHolderJet α m Ω g :=
  ⟨f.contDiffOn hg, fun _ h _ => ⟨_, (f.holderOnWith_iteratedFDeriv hg).mono h⟩⟩

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- Hölder jets of a single ambient function on the finite cover extend
through the smooth atlas transitions to every atlas chart. -/
theorem AnnularChartCover.hasLocalHolderJet_of_open_cover (C : AnnularChartCover A)
    (Ω : Fin C.count → Opens (Vec l))
    (hcore : ∀ j, ball (C.center j) (C.radius j) ⊆ (Ω j : Set (Vec l)))
    (hsource : ∀ j, (Ω j : Set (Vec l)) ⊆ (A.param (C.index j)).source)
    (hα : 0 < α) (hα₁ : α ≤ 1) {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Γ → F) (hu : ∀ j, HasLocalHolderJet α m (Ω j)
      (fun p => u (A.param (C.index j) p))) (i : Fin A.count) :
    HasLocalHolderJet α m (A.param i).source (fun p => u (A.param i p)) := by
  apply HasLocalHolderJet.of_locally (A.param i).open_source
  intro p hp
  obtain ⟨j, q, hq, heq⟩ := C.covers (A.param i p)
  let x := A.param i
  let y := A.param (C.index j)
  let τ (z : Vec l) := y.symm (x z)
  let V := Ω j
  have hqV : q ∈ (V : Set (Vec l)) := hcore j hq
  have hqS : q ∈ y.source := hsource j hqV
  have ht : x p ∈ y.target := heq ▸ y.map_source hqS
  have hτq : τ p = q := by change y.symm (x p) = q; rw [← heq, y.left_inv hqS]
  have hτp : ContinuousAt τ p := (A.contDiffAt_transition hp ht 0).continuousAt
  have hs : ∀ᶠ z in 𝓝 p, z ∈ x.source := x.open_source.mem_nhds hp
  have ht' : ∀ᶠ z in 𝓝 p, x z ∈ y.target := x.continuousAt hp (y.open_target.mem_nhds ht)
  have hτ' : ∀ᶠ z in 𝓝 p, τ z ∈ (V : Set (Vec l)) :=
    hτp (V.isOpen.mem_nhds (hτq.symm ▸ hqV))
  have hnhds : {z | z ∈ x.source ∧ x z ∈ y.target ∧ τ z ∈ (V : Set (Vec l))} ∈ 𝓝 p := by
    filter_upwards [hs, ht', hτ'] with z hz hz' hz''
    exact ⟨hz, hz', hz''⟩
  obtain ⟨R, hR, hBR⟩ := Metric.mem_nhds_iff.mp hnhds
  have hτ : ContDiffOn ℝ (m + 1 : ℕ) τ (ball p R) := fun z hz =>
    (A.contDiffAt_transition (hBR hz).1 (hBR hz).2.1 (m + 1)).contDiffWithinAt
  have hmap : MapsTo τ (ball p R) V := fun z hz => (hBR hz).2.2
  have h := HasLocalHolderJet.comp_of_contDiffOn_succ isOpen_ball V.isOpen hα hα₁ m hmap (hu j) hτ
  have h' : HasLocalHolderJet α m (ball p R) (fun z => u (x z)) := by
    refine h.congr isOpen_ball fun z hz => ?_
    change u (y (y.symm (x z))) = u (x z)
    rw [y.right_inv (hBR hz).2.1]
  have hsmall : closedBall p (R / 2) ⊆ ball p R := closedBall_subset_ball (by linarith)
  obtain ⟨B, hB⟩ := h'.2 _ hsmall (isCompact_closedBall _ _)
  exact ⟨R / 2, by positivity, h'.1.mono (ball_subset_closedBall.trans hsmall),
    B, hB.mono ball_subset_closedBall⟩

/-- Local Hölder jets on the doubled height charts extend across all
atlas transitions. -/
theorem AnnularChartCover.hasLocalHolderJet_of_cover (C : AnnularChartCover A)
    (hα : 0 < α) (hα₁ : α ≤ 1) {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Γ → F) (hu : ∀ j, HasLocalHolderJet α m (C.heightChartOpens j)
      (fun p => u (A.param (C.index j) p))) (i : Fin A.count) :
    HasLocalHolderJet α m (A.param i).source (fun p => u (A.param i p)) :=
  C.hasLocalHolderJet_of_open_cover C.heightChartOpens
    (fun j => ball_subset_ball (by linarith only [(C.good j).1]))
    (fun j => ball_subset_closedBall.trans (C.good j).2) hα hα₁ u hu i

/-- Local Hölder regularity on every atlas chart suffices to encode a
compatible global field on the fixed compactly contained chart domains. -/
def localHolderNormalChartField (C : AnnularChartCover A) (m : ℕ) (v : NormalSection Γ)
    (hv : ∀ i, HasLocalHolderJet α m (A.param i).source (fun q => (v (A.param i q)).val)) :
    linkNormalChartHolderSpace C m α := by
  let f (j : Fin C.count) (q : Vec l) := (v (A.param (C.index j) q)).val
  let Ω (j : Fin C.count) := C.heightChartOpens j
  let K (j : Fin C.count) := closedBall (C.center j) (2 * C.radius j)
  have hsource (j : Fin C.count) : K j ⊆ (A.param (C.index j)).source := (C.good j).2
  have hsub (j : Fin C.count) : (Ω j : Set (Vec l)) ⊆ K j := ball_subset_closedBall
  have hcomp (j : Fin C.count) : IsCompact (K j) := isCompact_closedBall _ _
  have hcont (j : Fin C.count) : ContDiffOn ℝ m (f j) (Ω j) :=
    (hv (C.index j)).1.mono ((hsub j).trans (hsource j))
  have hbdd (j : Fin C.count) : ∀ i ≤ m, ∃ B, ∀ x : Ω j, ‖iteratedFDeriv ℝ i (f j) x‖ ≤ B := by
    intro i hi
    have hDcont : ContinuousOn (iteratedFDeriv ℝ i (f j)) (K j) := by
      intro x hx
      have h := (hv (C.index j)).1.contDiffAt ((A.param (C.index j)).open_source.mem_nhds (hsource j hx))
      exact (h.continuousAt_iteratedFDeriv (k := i) (by exact_mod_cast hi)).continuousWithinAt
    obtain ⟨B, hB⟩ := (hcomp j).exists_bound_of_continuousOn hDcont
    exact ⟨B, fun x => hB x (hsub j x.property)⟩
  have hholder (j : Fin C.count) : MemHolder α fun x : Ω j => iteratedFDeriv ℝ m (f j) x := by
    obtain ⟨L, hL⟩ := (hv (C.index j)).2 (K j) (hsource j) (hcomp j)
    exact (HolderOnWith.holderWith (hL.mono (hsub j))).memHolder
  let U : LinkHolderChartJets C m α := fun j =>
    CkHolderSpaceOn.ofContDiffOn (f j) (hcont j) (hbdd j) (hholder j)
  have hU (j : Fin C.count) (p : Ω j) : U j p = f j p :=
    CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _ _
  refine ⟨U, (mem_linkNormalChartHolderSpace C m U).2 ⟨?_, ?_⟩⟩
  · intro j p
    rw [hU]
    exact (v (A.param (C.index j) p)).property
  · intro i p j q heq
    rw [hU, hU]
    exact congrArg (fun θ : Γ => (v θ).val) heq

theorem localHolderNormalChartField_apply (C : AnnularChartCover A) (m : ℕ) (v : NormalSection Γ)
    (hv : ∀ i, HasLocalHolderJet α m (A.param i).source (fun q => (v (A.param i q)).val))
    (j : Fin C.count) (p : C.heightChartOpens j) :
    (localHolderNormalChartField C m v hv).val j p = (v (A.param (C.index j) p)).val := by
  change CkHolderSpaceOn.ofContDiffOn _ _ _ _ _ = _
  exact CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _ _

/-- The locally higher-Hölder representative of a weak height lifts to the
fixed higher Hölder height space, preserving the original weak height. -/
theorem exists_linkHigherHolderHeight_of_hasLocalHolderJet (C : AnnularChartCover A)
    (hα : α ≤ 1) (n : ℕ) (u : linkNormalHolderHeightSpace C α)
    (hu : ∀ i, HasLocalHolderJet α (2 + n) (A.param i).source
      (fun q => (holderHeightSection C u (A.param i q)).val)) :
    ∃ U, linkHigherHolderHeightInclusionL C hα n U = u := by
  let U := localHolderNormalChartField C (2 + n) (holderHeightSection C u) hu
  refine ⟨U, ?_⟩
  apply Subtype.ext
  funext j
  apply CkHolderSpaceOn.ext
  intro p
  change (linkNormalChartHolderInclusionL C hα 2 n U).val j p = u.val j p
  rw [linkNormalChartHolderInclusionL_apply]
  exact (localHolderNormalChartField_apply C _ _ hu j p).trans
    (holderHeightSection_apply _ _ _ _)

end

end Schauder.Analyticity
