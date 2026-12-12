import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyHolderCompactSubchart

/-! # Projected Hölder curvature over a finite chart cover -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal Topology

variable {d l : ℕ} {Γ : Set (Vec d)} {α : ℝ≥0}

private theorem exists_ball_analyticOnNhd_pi {ι : Type*} [Fintype ι]
    {E F : ι → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, CompleteSpace (F j)]
    (f : ∀ j, E j → F j) (good : ∀ j, E j → Prop)
    (hf : ∀ j, AnalyticAt ℝ (f j) 0) (hgood : ∀ j, ∀ᶠ x in 𝓝 0, good j x) :
    ∃ δ > 0, AnalyticOnNhd ℝ (fun (x : ∀ j, E j) j => f j (x j)) (ball 0 δ) ∧
      ∀ x ∈ ball (0 : ∀ j, E j) δ, ∀ j, good j (x j) := by
  let P (j : ι) : (∀ j, E j) →L[ℝ] E j := ContinuousLinearMap.proj j
  have hCoord (j : ι) : AnalyticAt ℝ (fun x : ∀ k, E k => f j (x j)) 0 := by
    exact (hf j).comp_of_eq ((P j).analyticAt 0) (map_zero (P j))
  have hAnalytic : AnalyticAt ℝ (fun (x : ∀ j, E j) j => f j (x j)) 0 :=
    AnalyticAt.pi hCoord
  have hAll : ∀ᶠ x : (∀ j, E j) in 𝓝 0, ∀ j, good j (x j) :=
    Filter.eventually_all.mpr fun j =>
      ((P j).continuous.tendsto' 0 0 (map_zero (P j))).eventually (hgood j)
  have hNear : {x : ∀ j, E j | AnalyticAt ℝ (fun (y : ∀ j, E j) j => f j (y j)) x ∧
      ∀ j, good j (x j)} ∈ 𝓝 0 := hAnalytic.eventually_analyticAt.and hAll
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hNear
  exact ⟨δ, hδ, fun _ hx => (hball hx).1, fun _ hx => (hball hx).2⟩

set_option maxHeartbeats 800000 in
/-- The compact chart curvature maps assemble into an analytic map of finite
products on one ball of chart heights. On compatible heights representing an
embedded normal graph regular on every core, all components simultaneously
agree with the original-normal projected geometric curvature. The domain of
each height is enlarged so the curvature uses ordinary derivatives on the core. -/
theorem exists_analyticOnNhd_geometricCurvature_on_chart_cover
    (A : LinkAtlas l Γ) (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (hα₀ : 0 < α) :
    let Ω (j : Fin C.count) : TopologicalSpace.Opens (Vec l) :=
      ⟨ball (C.center j) (2 * C.radius j), isOpen_ball⟩
    let K (j : Fin C.count) := closedBall (C.center j) (C.radius j)
    ∃ (δ : ℝ) (F : (∀ j, CkHolderSpaceOn 2 α (Ω j) (Vec d)) →
        ∀ j, HolderSpace α (K j) (Vec d)),
      0 < δ ∧ AnalyticOnNhd ℝ F (ball 0 δ) ∧
      ∀ V ∈ ball 0 δ, ∀ v : NormalSection Γ,
        (∀ (j) (q : Ω j), (v (A.param (C.index j) q)).val = V j q) →
        Topology.IsEmbedding (linkDirection v) →
        (∀ (j) (p : K j), Function.Injective
          (fderiv ℝ (fun q => (linkNormalGraphChart A v (C.index j) q).val) p)) →
        ∀ (j) (p : K j), F V j p =
          (projectedLinkMeanCurvatureInChart A v (C.index j) p).val := by
  classical
  let Ω (j : Fin C.count) : TopologicalSpace.Opens (Vec l) :=
    ⟨ball (C.center j) (2 * C.radius j), isOpen_ball⟩
  let K (j : Fin C.count) := closedBall (C.center j) (C.radius j)
  let Good (j : Fin C.count)
      (F : CkHolderSpaceOn 2 α (Ω j) (Vec d) → HolderSpace α (K j) (Vec d))
      (V : CkHolderSpaceOn 2 α (Ω j) (Vec d)) : Prop :=
    ∀ v : NormalSection Γ,
      (∀ q : Ω j, (v (A.param (C.index j) q)).val = V q) →
      Topology.IsEmbedding (linkDirection v) →
      (∀ p : K j, Function.Injective
        (fderiv ℝ (fun q => (linkNormalGraphChart A v (C.index j) q).val) p)) →
      ∀ p : K j, F V p = (projectedLinkMeanCurvatureInChart A v (C.index j) p).val
  have hLocal (j : Fin C.count) :
      ∃ F : CkHolderSpaceOn 2 α (Ω j) (Vec d) → HolderSpace α (K j) (Vec d),
        AnalyticAt ℝ F 0 ∧ ∀ᶠ V in 𝓝 0, Good j F V := by
    have hr := (C.good j).1
    have hlarge : C.radius j < 2 * C.radius j := by
      rw [two_mul]
      exact lt_add_of_pos_right _ hr
    exact exists_analyticAt_geometricCurvature_on_compact_subchart A (C.index j) hsphere
      (Ω := Ω j) (K := K j) (convex_ball _ _) (isCompact_closedBall _ _)
      ⟨C.center j, mem_closedBall_self hr.le⟩
      (convex_closedBall _ _) (closedBall_subset_ball hlarge)
      ((closedBall_subset_closedBall hlarge.le).trans (C.good j).2) hα hα₀
  choose F hF hEval using hLocal
  obtain ⟨δ, hδ, hAnalytic, hEvalAll⟩ :=
    exists_ball_analyticOnNhd_pi (E := fun j => CkHolderSpaceOn 2 α (Ω j) (Vec d))
      (F := fun j => HolderSpace α (K j) (Vec d)) F (fun j => Good j (F j)) hF hEval
  refine ⟨δ, fun V j => F j (V j), hδ, hAnalytic, ?_⟩
  intro V hV v hHeight hEmbed hRegular j
  exact hEvalAll V hV j v (hHeight j) hEmbed (hRegular j)

end Schauder.Analyticity
