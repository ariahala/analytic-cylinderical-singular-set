import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartEvaluation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderSpaces
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMinimalGraphAtlas

/-! # Joint smoothness in the parameter and the spatial chart -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti TopologicalSpace
open scoped NNReal ContDiff Topology

noncomputable section

universe u

/-- Compatible analytic chart representatives at every finite Hölder order
have jointly smooth evaluation on the common parameter domain. -/
theorem contDiffOn_of_analyticOnNhd_holderChartFamily
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set P} (hs : IsOpen s) (Ω : Opens E) (α : ℝ≥0)
    (v : P → E → F) (V : ∀ m : ℕ, P → CkHolderSpaceOn (2 + m) α Ω F)
    (hV : ∀ m, AnalyticOnNhd ℝ (V m) s)
    (heq : ∀ m b, b ∈ s → ∀ x : Ω, V m b x = v b x) :
    ContDiffOn ℝ ∞ (fun z : P × E => v z.1 z.2) (s ×ˢ (Ω : Set E)) := by
  refine contDiffOn_infty.mpr fun m => ?_
  have hB : ContDiffOn ℝ m (fun z : P × E => V m z.1) (s ×ˢ (Ω : Set E)) :=
    ((hV m).contDiffOn hs.uniqueDiffOn).comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  have hEval (k : ℕ) (hk : k = m + 2) : ContDiffOn ℝ m (chartEvalL (F := F) Ω k α) Ω := by
    subst k
    exact contDiffOn_chartEvalL Ω α m
  have hE := hEval (2 + m) (Nat.add_comm 2 m)
  have hX : ContDiffOn ℝ m (fun z : P × E => chartEvalL (F := F) Ω (2 + m) α z.2)
      (s ×ˢ (Ω : Set E)) := hE.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  refine (hX.clm_apply hB).congr fun z hz => ?_
  change v z.1 z.2 = chartEvalL Ω (2 + m) α z.2 (V m z.1)
  rw [chartEvalL_apply hz.2]
  exact (heq m z.1 hz.1 ⟨z.2, hz.2⟩).symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option maxHeartbeats 850000 in
/-- The compatible higher lifts of a family give joint smoothness on the
finite doubled chart cover. -/
theorem contDiffOn_holderHeightSection_on_heightChart
    (C : AnnularChartCover A) (hα : α ≤ 1) {s : Set P} (hs : IsOpen s)
    (V : P → linkNormalHolderHeightSpace C α)
    (U : ∀ m : ℕ, P → linkNormalChartHolderSpace C (2 + m) α)
    (hU : ∀ m, AnalyticOnNhd ℝ (U m) s)
    (hV : ∀ m b, b ∈ s → linkHigherHolderHeightInclusionL C hα m (U m b) = V b)
    (j : Fin C.count) :
    ContDiffOn ℝ ∞ (fun z : P × Vec l => (holderHeightSection C (V z.1) (A.param (C.index j) z.2)).val)
      (s ×ˢ (C.heightChartOpens j : Set (Vec l))) := by
  let eval (m : ℕ) : linkNormalChartHolderSpace C (2 + m) α →L[ℝ]
      CkHolderSpaceOn (2 + m) α (C.heightChartOpens j) (Vec d) :=
    (ContinuousLinearMap.proj (φ := fun i : Fin C.count =>
      CkHolderSpaceOn (2 + m) α (C.heightChartOpens i) (Vec d)) j).comp
      (linkNormalChartHolderSpace C (2 + m) α).subtypeL
  let v (b : P) (x : Vec l) := (holderHeightSection C (V b) (A.param (C.index j) x)).val
  refine contDiffOn_of_analyticOnNhd_holderChartFamily hs (C.heightChartOpens j) α v
    (fun m b => eval m (U m b)) ?_ ?_
  · intro m b hb
    exact ((eval m).analyticAt (U m b)).comp (hU m b hb)
  · intro m b hb x
    change (U m b).val j x = (holderHeightSection C (V b) (A.param (C.index j) x)).val
    have h := holderHeightSection_linkHigherHolderHeightInclusionL_apply C hα m (U m b) j x
    rw [hV m b hb] at h
    exact h.symm

set_option maxHeartbeats 850000 in
/-- Joint smoothness of the normal height transfers from the doubled
chart cover to every chart of the reference atlas. -/
theorem contDiffOn_holderHeightSection_joint
    (C : AnnularChartCover A) (hα : α ≤ 1) {s : Set P} (hs : IsOpen s)
    (V : P → linkNormalHolderHeightSpace C α)
    (U : ∀ m : ℕ, P → linkNormalChartHolderSpace C (2 + m) α)
    (hU : ∀ m, AnalyticOnNhd ℝ (U m) s)
    (hV : ∀ m b, b ∈ s → linkHigherHolderHeightInclusionL C hα m (U m b) = V b)
    (i : Fin A.count) :
    ContDiffOn ℝ ∞ (fun z : P × Vec l => (holderHeightSection C (V z.1) (A.param i z.2)).val)
      (s ×ˢ (A.param i).source) := by
  rintro ⟨b, p⟩ ⟨hb, hp⟩
  obtain ⟨j, q, hq, heq⟩ := C.covers (A.param i p)
  let x := A.param i
  let y := A.param (C.index j)
  let Ω := C.heightChartOpens j
  have hqΩ : q ∈ (Ω : Set (Vec l)) := ball_subset_ball (by linarith only [(C.good j).1]) hq
  have hqS : q ∈ y.source := (C.good j).2 (ball_subset_closedBall hqΩ)
  have ht : x p ∈ y.target := heq ▸ y.map_source hqS
  let τ (z : Vec l) := y.symm (x z)
  have he : τ p = q := by change y.symm (x p) = q; rw [← heq, y.left_inv hqS]
  have hτ : ContDiffAt ℝ ∞ τ p := contDiffAt_infty.mpr fun n => A.contDiffAt_transition hp ht n
  have hτsnd : ContDiffAt ℝ ∞ (fun z : P × Vec l => τ z.2) (b, p) :=
    ContDiffAt.comp (f := Prod.snd) (g := τ) (b, p) hτ contDiffAt_snd
  have htτ : ContDiffAt ℝ ∞ (fun z : P × Vec l => (z.1, τ z.2)) (b, p) :=
    contDiffAt_fst.prodMk hτsnd
  have hqN : (s ×ˢ (Ω : Set (Vec l))) ∈ 𝓝 (b, τ p) := (hs.prod Ω.isOpen).mem_nhds
    ⟨hb, he.symm ▸ hqΩ⟩
  have hJ := contDiffOn_holderHeightSection_on_heightChart C hα hs V U hU hV j
  apply ContDiffAt.contDiffWithinAt
  apply ((hJ.contDiffAt hqN).comp (b, p) htτ).congr_of_eventuallyEq
  have hsnd : ContinuousAt (fun z : P × Vec l => z.2) (b, p) := continuousAt_snd
  have hN : {z | x z ∈ y.target} ∈ 𝓝 p := x.continuousAt hp (y.open_target.mem_nhds ht)
  have hS : ∀ᶠ z : P × Vec l in 𝓝 (b, p), x z.2 ∈ y.target := hsnd hN
  filter_upwards [hS] with z hz
  change (holderHeightSection C (V z.1) (x z.2)).val =
    (holderHeightSection C (V z.1) (y (y.symm (x z.2)))).val
  rw [y.right_inv hz]

set_option maxHeartbeats 850000 in
/-- Spherical normalization of a jointly smooth family of normal heights
is jointly smooth in the parameter and the spatial chart. -/
theorem contDiffOn_linkNormalGraphChart_joint
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1)
    {s : Set P} (hs : IsOpen s) (V : P → linkNormalHolderHeightSpace C α)
    (U : ∀ m : ℕ, P → linkNormalChartHolderSpace C (2 + m) α)
    (hU : ∀ m, AnalyticOnNhd ℝ (U m) s)
    (hV : ∀ m b, b ∈ s → linkHigherHolderHeightInclusionL C hα m (U m b) = V b)
    (i : Fin A.count) :
    ContDiffOn ℝ ∞ (fun z : P × Vec l => (linkNormalGraphChart A (holderHeightSection C (V z.1)) i z.2).val)
      (s ×ˢ (A.param i).source) := by
  rintro ⟨b, p⟩ ⟨hb, hp⟩
  let h (z : P × Vec l) := (holderHeightSection C (V z.1) (A.param i z.2)).val
  let f (z : P × Vec l) := (A.param i z.2).val + h z
  have hh : ContDiffAt ℝ ∞ h (b, p) :=
    (contDiffOn_holderHeightSection_joint C hα hs V U hU hV i).contDiffAt
      ((hs.prod (A.param i).open_source).mem_nhds ⟨hb, hp⟩)
  let x (q : Vec l) : Vec d := (A.param i q).val
  have href : ContDiffAt ℝ ∞ x p :=
    contDiffAt_infty.mpr fun n => (A.smooth_param i n).contDiffAt ((A.param i).open_source.mem_nhds hp)
  have hx : ContDiffAt ℝ ∞ (fun z : P × Vec l => x z.2) (b, p) :=
    ContDiffAt.comp (f := Prod.snd) (g := x) (b, p) href contDiffAt_snd
  have hf : ContDiffAt ℝ ∞ f (b, p) := hx.add hh
  have hne : f (b, p) ≠ 0 := by
    intro hz
    have hmem := Metric.mem_sphere.mp
      (linkDirection_mem_sphere (holderHeightSection C (V b)) (A.param i p) (hsphere _))
    change dist (‖f (b, p)‖⁻¹ • f (b, p)) 0 = 1 at hmem
    rw [hz] at hmem
    simp at hmem
  exact (((hf.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hf).contDiffWithinAt

end

end Schauder.Analyticity
