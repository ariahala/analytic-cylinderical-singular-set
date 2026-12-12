import Mathlib.MeasureTheory.Integral.PeakFunction

/-! # Positive polynomial-weighted integrals at an exposed maximum -/

namespace Schauder.Analyticity

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology

/-- Powers of a positive continuous function with a unique maximum detect
a continuous scalar test positive at that maximum. -/
theorem exists_integral_mul_pow_pos_of_unique_max {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (f g : X → ℝ) (x₀ : X) (hf : Continuous f) (hg : Continuous g)
    (hpos : ∀ x, 0 < f x) (hmax : ∀ x, x ≠ x₀ → f x < f x₀) (hg₀ : 0 < g x₀) :
    ∃ n : ℕ, 0 < ∫ x, f x ^ n * g x ∂μ := by
  have h := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := μ) (s := univ) (x₀ := x₀) isCompact_univ hf.continuousOn
    (fun x _ hx => hmax x hx) (fun x _ => (hpos x).le) (hpos x₀) (by simp) hg.continuousOn
  obtain ⟨n, hn⟩ := (h.eventually (Ioi_mem_nhds hg₀)).exists
  have hmul : 0 < (∫ x, f x ^ n ∂μ)⁻¹ * ∫ x, f x ^ n * g x ∂μ := by
    simpa only [setIntegral_univ, smul_eq_mul, mem_Ioi] using hn
  exact ⟨n, pos_of_mul_pos_right hmul (inv_nonneg.mpr (integral_nonneg (fun x => pow_nonneg (hpos x).le n)))⟩

end Schauder.Analyticity
