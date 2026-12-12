import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySmoothHolderHeight
import Schauder.Analyticity.Foundations.StandingHypotheses.LinkModel

/-! # Convergence of small minimal graph heights in the Hölder norm -/

namespace Schauder.Analyticity

open Filter Metric
open scoped NNReal Topology

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- The uniform estimate from `C²` to `C^{2,α}` for small minimal graphs on the fixed chart cover.
The chart bounds use the same enlarged balls as the Hölder height encoding. -/
def HasMinimalGraphHolderEstimate (C : AnnularChartCover A) (hα : α ≤ 1) : Prop :=
  ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
    ∀ (v : SmoothNormalSection A) (η : ℝ), isMinimalLinkGraph A v → 0 < η → η < δ →
      (∀ (j : Fin C.count) (m : Fin 3), ∀ p ∈ closedBall (C.center j) (2 * C.radius j),
        ‖iteratedFDeriv ℝ (m : ℕ) (fun q => (v.val (A.param (C.index j) q)).val) p‖ < η) →
      ‖smoothLinkHolderHeight C hα v‖ ≤ K * η

/-- The uniform minimal-graph estimate upgrades compact-open `C²` convergence to convergence
in the global Hölder height norm. -/
theorem HasMinimalGraphHolderEstimate.tendsto
    {C : AnnularChartCover A} {hα : α ≤ 1} (h : HasMinimalGraphHolderEstimate C hα)
    {X : Type*} {F : Filter X} {w : X → SmoothNormalSection A}
    (hC2 : tendsToZeroC2 A w F) (hmin : ∀ᶠ t in F, isMinimalLinkGraph A (w t)) :
    Tendsto (fun t => smoothLinkHolderHeight C hα (w t)) F (𝓝 0) := by
  obtain ⟨K, δ, hK, hδ, hestimate⟩ := h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := min (δ / 2) (ε / K / 2)
  have hη₀ : 0 < η := lt_min (half_pos hδ) (half_pos (div_pos hε hK))
  have hηδ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hηε : K * η < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp ((min_le_right _ _).trans_lt (half_lt_self (div_pos hε hK)))
  have hsmall : ∀ᶠ t in F, ∀ (j : Fin C.count) (m : Fin 3),
      ∀ p ∈ closedBall (C.center j) (2 * C.radius j),
        ‖iteratedFDeriv ℝ (m : ℕ) (fun q => ((w t).val (A.param (C.index j) q)).val) p‖ < η :=
    Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun m =>
      hC2 (C.index j) _ (isCompact_closedBall _ _) (C.good j).2 m
        (Nat.le_of_lt_succ m.isLt) η hη₀
  filter_upwards [hmin, hsmall] with t htmin htsmall
  change dist (smoothLinkHolderHeight C hα (w t)).val (0 : LinkHolderChartHeights C α) < ε
  rw [dist_zero_right]
  exact (hestimate (w t) η htmin hη₀ hηδ htsmall).trans_lt hηε

end Schauder.Analyticity
