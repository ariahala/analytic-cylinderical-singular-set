import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightSection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection
import TauCeti.Analysis.Holder.MeanValue

/-! # Higher finite-chart Hölder spaces for normal link sections -/

namespace Schauder.Analyticity

open Metric Set TauCeti TopologicalSpace
open scoped NNReal ContDiff

open private normalChartSubmodule isClosed_normalChartSubmodule
  heightProductEval from Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkNormalHolderChartSpaces
open private holderDerivativeAtL holderDerivativeAtL_apply from
  Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightChartJets

noncomputable section

set_option maxHeartbeats 850000

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- The product of the higher Hölder spaces on the fixed doubled charts. -/
abbrev LinkHolderChartJets (C : AnnularChartCover A) (m : ℕ) (α : ℝ≥0) :=
  ∀ j, CkHolderSpaceOn m α (C.heightChartOpens j) (Vec d)

private def chartJetEvalL {Ω : Opens (Vec l)} (m : ℕ) (p : Ω) :
    CkHolderSpaceOn m α Ω (Vec d) →L[ℝ] Vec d :=
  LinearMap.mkContinuous
    { toFun := fun u => u p
      map_add' := fun u v => congrFun (CkHolderSpaceOn.coe_add u v) p
      map_smul' := fun c u => congrFun (CkHolderSpaceOn.coe_smul c u) p }
    1 fun u => by
      change ‖u p‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using u.norm_apply_le p

private def chartJetProductEvalL (C : AnnularChartCover A) (m : ℕ) (j : Fin C.count)
    (p : C.heightChartOpens j) : LinkHolderChartJets C m α →L[ℝ] Vec d :=
  (chartJetEvalL (α := α) m p).comp (ContinuousLinearMap.proj j)

/-- Compatible normal chart fields of arbitrary finite Hölder order. -/
def linkNormalChartHolderSpace (C : AnnularChartCover A) (m : ℕ) (α : ℝ≥0) :
    Submodule ℝ (LinkHolderChartJets C m α) :=
  normalChartSubmodule (fun j (p : C.heightChartOpens j) => A.param (C.index j) p)
    (chartJetProductEvalL (α := α) C m)

theorem mem_linkNormalChartHolderSpace (C : AnnularChartCover A) (m : ℕ)
    (W : LinkHolderChartJets C m α) :
    W ∈ linkNormalChartHolderSpace C m α ↔
      (∀ j (p : C.heightChartOpens j), W j p ∈ sphericalNormalFiber Γ (A.param (C.index j) p)) ∧
      ∀ i (p : C.heightChartOpens i) j (q : C.heightChartOpens j),
        A.param (C.index i) p = A.param (C.index j) q → W i p = W j q :=
  Iff.rfl

theorem isClosed_linkNormalChartHolderSpace (C : AnnularChartCover A) (m : ℕ) (α : ℝ≥0) :
    IsClosed (linkNormalChartHolderSpace C m α : Set (LinkHolderChartJets C m α)) :=
  isClosed_normalChartSubmodule _ _

instance (C : AnnularChartCover A) (m : ℕ) :
    CompleteSpace (linkNormalChartHolderSpace C m α) :=
  (isClosed_linkNormalChartHolderSpace C m α).completeSpace_coe

theorem linkNormalChartHolderSpace_two (C : AnnularChartCover A) (α : ℝ≥0) :
    linkNormalChartHolderSpace C 2 α = linkNormalHolderHeightSpace C α :=
  rfl

private def chartHolderInclusionL (Ω : Opens (Vec l)) (hconv : Convex ℝ (Ω : Set (Vec l)))
    (hα : α ≤ 1) (m : ℕ) : ∀ n : ℕ,
    CkHolderSpaceOn (m + n) α Ω (Vec d) →L[ℝ] CkHolderSpaceOn m α Ω (Vec d)
  | 0 => ContinuousLinearMap.id ℝ _
  | n + 1 => (chartHolderInclusionL Ω hconv hα m n).comp
      (CkHolderSpaceOn.inclusionSuccL hconv hα)

private theorem chartHolderInclusionL_apply (Ω : Opens (Vec l))
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1) (m n : ℕ)
    (f : CkHolderSpaceOn (m + n) α Ω (Vec d)) (p : Ω) :
    chartHolderInclusionL Ω hconv hα m n f p = f p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (ih (CkHolderSpaceOn.inclusionSuccL hconv hα f)).trans
      (CkHolderSpaceOn.inclusionSuccL_apply hconv hα f p)

/-- The order-lowering embedding of normal Hölder fields preserves every
point value on the chart cover. -/
def linkNormalChartHolderInclusionL (C : AnnularChartCover A) (hα : α ≤ 1) (m n : ℕ) :
    linkNormalChartHolderSpace C (m + n) α →L[ℝ] linkNormalChartHolderSpace C m α := by
  let I : LinkHolderChartJets C (m + n) α →L[ℝ] LinkHolderChartJets C m α :=
    ContinuousLinearMap.pi fun j =>
      (chartHolderInclusionL (C.heightChartOpens j) (convex_ball _ _) hα m n).comp
        (ContinuousLinearMap.proj j)
  have hI (W : LinkHolderChartJets C (m + n) α) (j : Fin C.count) (p : C.heightChartOpens j) :
      I W j p = W j p :=
    chartHolderInclusionL_apply _ _ _ _ _ _ _
  refine (I.comp (linkNormalChartHolderSpace C (m + n) α).subtypeL).codRestrict _ fun W => ?_
  change I W.val ∈ linkNormalChartHolderSpace C m α
  apply (mem_linkNormalChartHolderSpace C m (I W.val)).2
  obtain ⟨hn, ho⟩ := (mem_linkNormalChartHolderSpace C (m + n) W.val).1 W.property
  exact ⟨fun j p => (hI W.val j p).symm ▸ hn j p, fun i p j q h => by
    rw [hI, hI, ho i p j q h]⟩

theorem linkNormalChartHolderInclusionL_apply (C : AnnularChartCover A) (hα : α ≤ 1) (m n : ℕ)
    (W : linkNormalChartHolderSpace C (m + n) α) (j : Fin C.count) (p : C.heightChartOpens j) :
    (linkNormalChartHolderInclusionL C hα m n W).val j p = W.val j p :=
  chartHolderInclusionL_apply _ _ _ _ _ _ _

theorem linkNormalChartHolderInclusionL_injective (C : AnnularChartCover A) (hα : α ≤ 1)
    (m n : ℕ) : Function.Injective (linkNormalChartHolderInclusionL C hα m n) := by
  intro V W h
  apply Subtype.ext
  funext j
  apply CkHolderSpaceOn.ext
  intro p
  have h' := congrArg (fun U : linkNormalChartHolderSpace C m α => U.val j p) h
  simpa only [linkNormalChartHolderInclusionL_apply] using h'

/-- The lower-order representation of a higher Hölder height in the original
chartwise C² Hölder space. -/
def linkHigherHolderHeightInclusionL (C : AnnularChartCover A) (hα : α ≤ 1) (n : ℕ) :
    linkNormalChartHolderSpace C (2 + n) α →L[ℝ] linkNormalHolderHeightSpace C α :=
  linkNormalChartHolderInclusionL C hα 2 n

theorem linkHigherHolderHeightInclusionL_injective (C : AnnularChartCover A)
    (hα : α ≤ 1) (n : ℕ) : Function.Injective (linkHigherHolderHeightInclusionL C hα n) :=
  linkNormalChartHolderInclusionL_injective C hα 2 n

theorem holderHeightSection_linkHigherHolderHeightInclusionL_apply (C : AnnularChartCover A)
    (hα : α ≤ 1) (n : ℕ) (W : linkNormalChartHolderSpace C (2 + n) α)
    (j : Fin C.count) (p : C.heightChartOpens j) :
    (holderHeightSection C (linkHigherHolderHeightInclusionL C hα n W) (A.param (C.index j) p)).val =
      W.val j p :=
  (holderHeightSection_apply _ _ _ _).trans (linkNormalChartHolderInclusionL_apply _ _ _ _ _ _ _)

private def chartZeroHolderCoreL (C : AnnularChartCover A) (j : Fin C.count) :
    CkHolderSpaceOn 0 α (C.heightChartOpens j) (Vec d) →L[ℝ]
      HolderSpace α (C.curvatureChartCore j) (Vec d) :=
  (HolderSpace.compLipschitzL (C.coreToHeight j) (show LipschitzWith 1 (C.coreToHeight j) from
    (show Isometry (C.coreToHeight j) from fun _ _ => rfl).lipschitzWith)).comp
    (holderDerivativeAtL (0 : Fin 0 → Vec l))

private theorem chartZeroHolderCoreL_apply (C : AnnularChartCover A) (j : Fin C.count)
    (W : CkHolderSpaceOn 0 α (C.heightChartOpens j) (Vec d)) (p : C.curvatureChartCore j) :
    chartZeroHolderCoreL C j W p = W (C.coreToHeight j p) := by
  simp only [chartZeroHolderCoreL, ContinuousLinearMap.comp_apply, HolderSpace.compLipschitzL_apply,
    holderDerivativeAtL_apply]
  rfl

private def linkNormalChartHolderZeroToCurvatureL (C : AnnularChartCover A) :
    linkNormalChartHolderSpace C 0 α →L[ℝ] linkNormalHolderCurvatureSpace C α := by
  let Z := linkNormalChartHolderSpace C 0 α
  let T : Z →L[ℝ] LinkHolderChartCurvatures C α :=
    (ContinuousLinearMap.piMap (chartZeroHolderCoreL C)).comp Z.subtypeL
  have hT (W : Z) (j : Fin C.count) (p : C.curvatureChartCore j) :
      T W j p = W.val j (C.coreToHeight j p) := by
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.piMap,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply,
      chartZeroHolderCoreL_apply]
  refine T.codRestrict _ fun W => ?_
  apply (mem_linkNormalHolderCurvatureSpace C _).2
  obtain ⟨hn, ho⟩ := (mem_linkNormalChartHolderSpace C 0 W.val).1 W.property
  constructor
  · intro j p
    rw [hT]
    exact hn j (C.coreToHeight j p)
  · intro i p j q heq
    rw [hT, hT]
    exact ho i (C.coreToHeight i p) j (C.coreToHeight j q) heq

private theorem linkNormalChartHolderZeroToCurvatureL_apply (C : AnnularChartCover A)
    (W : linkNormalChartHolderSpace C 0 α) (j : Fin C.count) (p : C.curvatureChartCore j) :
    (linkNormalChartHolderZeroToCurvatureL C W).val j p = W.val j (C.coreToHeight j p) := by
  simp only [linkNormalChartHolderZeroToCurvatureL, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.piMap, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply, chartZeroHolderCoreL_apply]

/-- View the higher Hölder target as an order-zero compatible field on the
compact curvature cores. -/
def linkNormalChartHolderToCurvatureL (C : AnnularChartCover A) (hα : α ≤ 1) :
    ∀ m : ℕ, linkNormalChartHolderSpace C m α →L[ℝ] linkNormalHolderCurvatureSpace C α
  | 0 => linkNormalChartHolderZeroToCurvatureL C
  | m + 1 => (linkNormalChartHolderToCurvatureL C hα m).comp
      (linkNormalChartHolderInclusionL C hα m 1)

theorem linkNormalChartHolderToCurvatureL_apply (C : AnnularChartCover A) (hα : α ≤ 1)
    (m : ℕ) (W : linkNormalChartHolderSpace C m α) (j : Fin C.count) (p : C.curvatureChartCore j) :
    (linkNormalChartHolderToCurvatureL C hα m W).val j p = W.val j (C.coreToHeight j p) := by
  induction m with
  | zero => exact linkNormalChartHolderZeroToCurvatureL_apply C W j p
  | succ m ih =>
    exact (ih (linkNormalChartHolderInclusionL C hα m 1 W)).trans
      (linkNormalChartHolderInclusionL_apply C hα m 1 W j (C.coreToHeight j p))

theorem linkNormalChartHolderToCurvatureL_injective (C : AnnularChartCover A)
    (hα : α ≤ 1) (m : ℕ) : Function.Injective (linkNormalChartHolderToCurvatureL C hα m) := by
  intro V W h
  obtain ⟨_, hV⟩ := (mem_linkNormalChartHolderSpace C m V.val).1 V.property
  obtain ⟨_, hW⟩ := (mem_linkNormalChartHolderSpace C m W.val).1 W.property
  apply Subtype.ext
  funext j
  apply CkHolderSpaceOn.ext
  intro p
  obtain ⟨i, q, hq, heq⟩ := C.covers (A.param (C.index j) p)
  let q' : C.curvatureChartCore i := ⟨q, ball_subset_closedBall hq⟩
  have h' := congrArg (fun U : linkNormalHolderCurvatureSpace C α => U.val i q') h
  simp only [linkNormalChartHolderToCurvatureL_apply] at h'
  rw [hV j p i (C.coreToHeight i q') heq.symm, hW j p i (C.coreToHeight i q') heq.symm]
  exact h'

/-- Spatial regularity through order one above the Hölder order suffices to
encode a normal section on the fixed compactly contained chart domains. -/
def contDiffNormalChartHolderField (C : AnnularChartCover A) (hα : α ≤ 1) (m : ℕ)
    (v : NormalSection Γ)
    (hv : ∀ i, ContDiffOn ℝ (m + 1 : ℕ) (fun q => (v (A.param i q)).val) (A.param i).source) :
    linkNormalChartHolderSpace C m α := by
  let f (j : Fin C.count) (q : Vec l) := (v (A.param (C.index j) q)).val
  let Ω (j : Fin C.count) := C.heightChartOpens j
  let K (j : Fin C.count) := closedBall (C.center j) (2 * C.radius j)
  have hsource (j : Fin C.count) : K j ⊆ (A.param (C.index j)).source := (C.good j).2
  have hsub (j : Fin C.count) : (Ω j : Set (Vec l)) ⊆ K j := ball_subset_closedBall
  have hcont (j : Fin C.count) : ContDiffOn ℝ m (f j) (Ω j) :=
    ((hv (C.index j)).of_le (by exact_mod_cast m.le_succ)).mono ((hsub j).trans (hsource j))
  have hbdd (j : Fin C.count) : ∀ i ≤ m, ∃ B, ∀ x : Ω j, ‖iteratedFDeriv ℝ i (f j) x‖ ≤ B := by
    intro i hi
    have hDcont : ContinuousOn (iteratedFDeriv ℝ i (f j)) (K j) := by
      intro x hx
      have h := (hv (C.index j)).contDiffAt ((A.param (C.index j)).open_source.mem_nhds (hsource j hx))
      exact (h.continuousAt_iteratedFDeriv (k := i) (by exact_mod_cast hi.trans m.le_succ)).continuousWithinAt
    obtain ⟨B, hB⟩ := (isCompact_closedBall (C.center j) (2 * C.radius j)).exists_bound_of_continuousOn hDcont
    exact ⟨B, fun x => hB x (hsub j x.property)⟩
  have hholder (j : Fin C.count) :
      MemHolder α fun x : Ω j => iteratedFDeriv ℝ m (f j) x := by
    have hD : ContDiffOn ℝ 1 (iteratedFDeriv ℝ m (f j)) (K j) := by
      intro x hx
      have h := (hv (C.index j)).contDiffAt ((A.param (C.index j)).open_source.mem_nhds (hsource j hx))
      have hm : (1 : WithTop ℕ∞) + (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
        rw [add_comm]
        norm_cast
      exact (h.iteratedFDeriv_right hm).contDiffWithinAt
    obtain ⟨L, hL⟩ := hD.exists_holderOnWith (convex_closedBall _ _) (isCompact_closedBall _ _) hα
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

theorem contDiffNormalChartHolderField_apply (C : AnnularChartCover A) (hα : α ≤ 1) (m : ℕ)
    (v : NormalSection Γ)
    (hv : ∀ i, ContDiffOn ℝ (m + 1 : ℕ) (fun q => (v (A.param i q)).val) (A.param i).source)
    (j : Fin C.count) (p : C.heightChartOpens j) :
    (contDiffNormalChartHolderField C hα m v hv).val j p = (v (A.param (C.index j) p)).val := by
  change CkHolderSpaceOn.ofContDiffOn _ _ _ _ _ = _
  exact CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _ _

/-- A weak height with the indicated spatial regularity admits a lift to
the fixed higher Hölder height space, with the same represented section. -/
theorem exists_linkHigherHolderHeight_of_contDiff (C : AnnularChartCover A)
    (hα : α ≤ 1) (n : ℕ) (u : linkNormalHolderHeightSpace C α)
    (hu : ∀ i, ContDiffOn ℝ ((2 + n) + 1 : ℕ)
      (fun q => (holderHeightSection C u (A.param i q)).val) (A.param i).source) :
    ∃ U, linkHigherHolderHeightInclusionL C hα n U = u := by
  let U := contDiffNormalChartHolderField C hα (2 + n) (holderHeightSection C u) hu
  refine ⟨U, ?_⟩
  apply Subtype.ext
  funext j
  apply CkHolderSpaceOn.ext
  intro p
  change (linkNormalChartHolderInclusionL C hα 2 n U).val j p = u.val j p
  rw [linkNormalChartHolderInclusionL_apply]
  exact (contDiffNormalChartHolderField_apply C hα _ _ hu j p).trans
    (holderHeightSection_apply _ _ _ _)

end

end Schauder.Analyticity
