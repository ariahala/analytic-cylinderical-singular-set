import Schauder.Estimates.Translation.Trace.TraceMollifierWeightedJets
import Schauder.Estimates.Translation.Trace.TranslationTraceCorrectionBounds

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Interval NNReal Topology RealInnerProductSpace

theorem degree_one_flux_mollified_slice_bounds :
∀ (n : ℕ), ∃ C : Fin n → ℝ≥0,
    ∀ {d : ℕ} {α K : ℝ≥0} (hα : 0 < α) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
      (F : Vec n → Vec d), HolderWith K α F →
      (∀ y, ‖F y‖ ≤ (K : ℝ) * r ^ (α : ℝ)) →
      let S := traceMollify (standardTraceBump n) F
      (∀ y, ‖S (r, y)‖ ≤ (K : ℝ) * r ^ (α : ℝ)) ∧
      ∀ y ∈ Metric.ball (0 : Vec n) 1, ∀ i : Fin n,
        ‖dirDeriv (tangentDir i) S (r, y)‖ ≤ (C i : ℝ) * (K : ℝ) * r ^ ((α : ℝ) - 1) := by
  intro n
  obtain ⟨A, B, hJets⟩ := exists_traceMollify_weighted_coordinate_bounds n
  refine ⟨fun i => A i.succ, ?_⟩
  intro d α K hα r hr F hF hFbound S
  refine ⟨fun y => norm_traceMollify_le_of_bound (standardTraceBump n) hFbound (r, y), ?_⟩
  intro y hy i
  obtain ⟨hFirst, _, _, _⟩ := hJets hα hF
  have hp : (r, y) ∈ cylinder n 1 := ⟨hr, hy⟩
  have hWeighted :
      ‖r • dirDeriv (tangentDir i) S (r, y)‖ ≤
        (A i.succ : ℝ) * ((K : ℝ) * r ^ (α : ℝ)) := by
    simpa only [coordDir, Fin.cases_succ] using hFirst i.succ (r, y) hp
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1] at hWeighted
  calc
    ‖dirDeriv (tangentDir i) S (r, y)‖ ≤
        (A i.succ : ℝ) * ((K : ℝ) * r ^ (α : ℝ)) / r := by
          apply (le_div_iff₀ hr.1).2
          rw [mul_comm ‖dirDeriv (tangentDir i) S (r, y)‖ r]
          exact hWeighted
    _ = (A i.succ : ℝ) * (K : ℝ) * r ^ ((α : ℝ) - 1) := by
      rw [Real.rpow_sub hr.1, Real.rpow_one]
      simp only [div_eq_mul_inv]
      ring

end Schauder
