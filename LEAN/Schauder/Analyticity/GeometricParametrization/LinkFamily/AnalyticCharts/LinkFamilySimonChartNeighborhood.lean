import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphChartTransfer

/-! # A common $C^2$ neighborhood for a normalized link chart -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped Topology

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The heights of a normalized link chart satisfy the given strict two-jet
bound on all the compact chart sets throughout a single parameter ball. -/
theorem NormalizedLinkChart.exists_ball_height_iteratedFDeriv_lt
    (chart : NormalizedLinkChart A k) (K : Fin A.count → Set (Vec l))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (A.param i).source) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ball 0 r ⊆ chart.domain ∧
      ∀ b : chart.domain, b.val ∈ ball 0 r → ∀ (i : Fin A.count) (j : ℕ), j ≤ 2 →
        ∀ p ∈ K i, ‖iteratedFDeriv ℝ j (fun q => ((chart.height b).val (A.param i q)).val) p‖ < η := by
  let zero : chart.domain := ⟨0, chart.zero_mem⟩
  have hsmall : ∀ᶠ b : chart.domain in 𝓝 zero, ∀ (i : Fin A.count) (j : Fin 3),
      ∀ p ∈ K i, ‖iteratedFDeriv ℝ (j : ℕ) (fun q => ((chart.height b).val (A.param i q)).val) p‖ < η :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      chart.height_tendsto i (K i) (hK i).1 (hK i).2 j (Nat.le_of_lt_succ j.isLt) η hη
  obtain ⟨s, hs, hdomain⟩ := Metric.mem_nhds_iff.mp (chart.isOpen_domain.mem_nhds chart.zero_mem)
  obtain ⟨t, ht, hheight⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  refine ⟨min s t, lt_min hs ht, (ball_subset_ball (min_le_left _ _)).trans hdomain, ?_⟩
  intro b hb i j hj
  have hb' : b ∈ ball zero t := ball_subset_ball (min_le_right s t) hb
  exact hheight b hb' i ⟨j, Nat.lt_succ_of_le hj⟩

end Schauder.Analyticity
