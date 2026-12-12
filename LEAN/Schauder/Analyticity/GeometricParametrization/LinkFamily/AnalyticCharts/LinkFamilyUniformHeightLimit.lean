import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightSection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection

/-! # Uniform convergence of the fields represented by convergent chart jets -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped ContDiff NNReal Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option maxHeartbeats 1500000 in
/-- Convergence of the recorded zeroth chart jets gives uniform convergence
of the actual normal heights on the link. -/
theorem AnnularChartCover.tendstoUniformly_holderHeightSection_of_zero_jet
    (C : AnnularChartCover A) (V : ℕ → linkNormalHolderHeightSpace C α)
    (W : linkNormalHolderHeightSpace C α)
    (h : ∀ j, Tendsto (fun n => ((V n).val j).iteratedFDeriv 0) atTop
      (𝓝 ((W.val j).iteratedFDeriv 0))) :
    TendstoUniformly (fun n θ => (holderHeightSection C (V n) θ).val)
      (fun θ => (holderHeightSection C W θ).val) atTop := by
  let E := continuousMultilinearCurryFin0 ℝ (Vec l) (Vec d)
  have hj (j : Fin C.count) : TendstoUniformly (fun n (p : C.heightChartOpens j) => (V n).val j p)
      (fun p : C.heightChartOpens j => W.val j p) atTop := by
    have h' : TendstoUniformly
        (fun n (p : C.heightChartOpens j) => ((V n).val j).iteratedFDeriv 0 p)
        (fun p : C.heightChartOpens j => (W.val j).iteratedFDeriv 0 p) atTop :=
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (h j)
    have hE := E.isometry.uniformContinuous.comp_tendstoUniformly h'
    change TendstoUniformly (fun n p => E (((V n).val j).iteratedFDeriv 0 p))
      (fun p => E ((W.val j).iteratedFDeriv 0 p)) atTop at hE
    exact hE
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hAll : ∀ᶠ n in (atTop : Filter ℕ), ∀ j (p : C.heightChartOpens j),
      dist (W.val j p) ((V n).val j p) < ε :=
    Filter.eventually_all.mpr fun j => Metric.tendstoUniformly_iff.mp (hj j) ε hε
  filter_upwards [hAll] with n hn θ
  obtain ⟨j, p, hp, rfl⟩ := C.covers θ
  have hR : C.radius j ≤ 2 * C.radius j := by linarith only [(C.good j).1]
  let q : C.heightChartOpens j := ⟨p, ball_subset_ball hR hp⟩
  change dist (holderHeightSection C W (A.param (C.index j) q)).val
    (holderHeightSection C (V n) (A.param (C.index j) q)).val < ε
  rw [holderHeightSection_apply, holderHeightSection_apply]
  exact hn j q

/-- The Hölder curvature tuple that reads a height agrees on the whole link
with that height's represented normal section. -/
theorem holderCurvatureEvalL_heightToCurvature_eq_holderHeightSection
    (C : AnnularChartCover A) (hα : α ≤ 1) (V : linkNormalHolderHeightSpace C α) (θ : Γ) :
    holderCurvatureEvalL C α θ (holderHeightToCurvatureL C hα V) = (holderHeightSection C V θ).val := by
  obtain ⟨j, p, hp, rfl⟩ := C.covers θ
  let q : C.curvatureChartCore j := ⟨p, ball_subset_closedBall hp⟩
  change holderCurvatureEvalL C α (A.param (C.index j) q) (holderHeightToCurvatureL C hα V) =
    (holderHeightSection C V (A.param (C.index j) (C.coreToHeight j q))).val
  rw [holderCurvatureEvalL_chart, holderHeightToCurvatureL_apply, holderHeightSection_apply]

end Schauder.Analyticity
