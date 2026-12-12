import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkNormalHolderChartSpaces
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessChartCores
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Cutoffs for the chart Sobolev area lift -/

namespace Schauder.Analyticity

open Filter Metric Set TopologicalSpace
open scoped ContDiff Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The inner chart balls still cover the link. Each has a smooth cutoff
equal to one on its closed core, with support inside an open convex parent
chart whose compact closure is contained in the original curvature core. -/
theorem AnnularChartCover.exists_innerAreaCutoffs (C : AnnularChartCover A) :
    ∃ (D : AnnularChartCover A) (parent : Fin D.count → Fin C.count)
      (Ω : Fin D.count → Opens (Vec l)) (χ : Fin D.count → Vec l → ℝ),
      (∀ j, D.index j = C.index (parent j)) ∧ ∀ j,
        IsCompact (closure (Ω j : Set (Vec l))) ∧
        closure (Ω j : Set (Vec l)) ⊆ C.curvatureChartCore (parent j) ∧
        Convex ℝ (Ω j : Set (Vec l)) ∧
        closedBall (D.center j) (D.radius j) ⊆ Ω j ∧
        ContDiff ℝ ∞ (χ j) ∧ range (χ j) ⊆ Icc (0 : ℝ) 1 ∧
        HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ Ω j ∧
        EqOn (χ j) (fun _ => 1) (closedBall (D.center j) (D.radius j)) := by
  obtain ⟨D,parent,hIndex,hNested⟩ := C.exists_inner_horizontal_cover 0
  let Ω (j : Fin D.count) : Opens (Vec l) :=
    ⟨ball (C.center (parent j)) (C.radius (parent j)), isOpen_ball⟩
  have hInner (j : Fin D.count) : closedBall (D.center j) (D.radius j) ⊆ Ω j := by
    intro x hx
    have hPoint : ((1 : ℝ),x,(0 : Vec 0)) ∈ unitAnnulusClosedChartCore D j (1/2) 2 1 := by
      change (1 : ℝ) ∈ Icc (1/2) 2 ∧ x ∈ closedBall (D.center j) (D.radius j) ∧
        (0 : Vec 0) ∈ closedBall 0 1
      exact ⟨by norm_num, hx, mem_closedBall_self zero_le_one⟩
    exact (hNested j hPoint).2.1
  have hClosure (j : Fin D.count) : closure (Ω j : Set (Vec l)) ⊆
      C.curvatureChartCore (parent j) :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  choose χ hχ hRange hOne hCompact hSupport using fun j =>
    (isCompact_closedBall (D.center j) (D.radius j)).exists_contDiff_cutoff_eventuallyEq_one
      (Ω j).isOpen (hInner j)
  refine ⟨D,parent,Ω,χ,hIndex,fun j => ⟨?_,hClosure j,convex_ball _ _,hInner j,
    hχ j,hRange j,hCompact j,hSupport j,?_⟩⟩
  · exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hClosure j)
  · exact fun x hx => (hOne j x hx).self_of_nhds

end Schauder.Analyticity
