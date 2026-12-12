import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphBootstrap

/-! # Small smooth minimal competitors in Hölder height balls -/

namespace Schauder.Analyticity

open Metric
open scoped NNReal

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- A single chartwise `C²` threshold puts every smooth geometrically minimal
height into the prescribed Hölder height ball. -/
theorem HasC2MinimalGraphHolderEstimate.exists_smoothLinkHolderHeight_mem_ball
    {C : AnnularChartCover A} {hα : α ≤ 1} (h : HasC2MinimalGraphHolderEstimate C hα)
    {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ (v : SmoothNormalSection A), isC2MinimalLinkGraph A v.val →
      (∀ (j : Fin C.count) (m : Fin 3), ∀ p ∈ closedBall (C.center j) (2 * C.radius j),
        ‖iteratedFDeriv ℝ (m : ℕ) (fun q => (v.val (A.param (C.index j) q)).val) p‖ < η) →
      smoothLinkHolderHeight C hα v ∈ ball 0 r := by
  obtain ⟨K, δ, hK, hδ, hestimate⟩ := h
  let η := min (δ / 2) (r / K / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos (div_pos hr hK))
  have hηδ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hηr : K * η < r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp ((min_le_right _ _).trans_lt (half_lt_self (div_pos hr hK)))
  refine ⟨η, hη, ?_⟩
  intro v hv hsmall
  change dist (smoothLinkHolderHeight C hα v).val (0 : LinkHolderChartHeights C α) < r
  rw [dist_zero_right]
  exact (hestimate v η hv hη hηδ hsmall).trans_lt hηr

end Schauder.Analyticity
