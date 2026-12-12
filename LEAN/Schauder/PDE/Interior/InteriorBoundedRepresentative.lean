import Schauder.Basic

namespace Schauder

open MeasureTheory Filter
open scoped NNReal

/-- Almost-everywhere bounded data on the unit ball have an integrable representative
that is bounded everywhere and vanishes outside the ball. -/
theorem exists_stronglyMeasurable_bounded_unitBall_representative {n m : ℕ}
    (u : Vec n → Vec m) (B : ℝ≥0) :
    let Ω := Metric.ball (0 : Vec n) 1
    AEStronglyMeasurable u (volume.restrict Ω) →
    (∀ᵐ x ∂volume.restrict Ω, ‖u x‖ ≤ (B : ℝ)) →
    ∃ v : Vec n → Vec m,
      StronglyMeasurable v ∧
      Integrable v volume ∧
      v =ᵐ[volume.restrict Ω] u ∧
      (∀ x ∉ Ω, v x = 0) ∧
      (∀ x, ‖v x‖ ≤ (B : ℝ)) := by
  intro Ω h hB
  classical
  have hΩ : MeasurableSet Ω := Metric.isOpen_ball.measurableSet
  let g := h.mk u
  have hg : StronglyMeasurable g := h.stronglyMeasurable_mk
  let S : Set (Vec n) := {x | ‖g x‖ ≤ (B : ℝ)}
  have hS : MeasurableSet S :=
    measurableSet_le hg.measurable.norm measurable_const
  let w := S.indicator g
  have hw : StronglyMeasurable w := hg.indicator hS
  have hwB (x : Vec n) : ‖w x‖ ≤ (B : ℝ) := by
    by_cases hx : x ∈ S
    · change ‖S.indicator g x‖ ≤ (B : ℝ)
      rw [Set.indicator_of_mem hx]
      exact hx
    · change ‖S.indicator g x‖ ≤ (B : ℝ)
      rw [Set.indicator_of_notMem hx, norm_zero]
      exact B.coe_nonneg
  let v := Ω.indicator w
  have hv : StronglyMeasurable v := hw.indicator hΩ
  have hvZero (x : Vec n) (hx : x ∉ Ω) : v x = 0 := by
    simp [v, hx]
  have hfinite : volume Ω ≠ ⊤ := by
    apply ne_of_lt
    apply measure_ball_lt_top
  have hwInt : IntegrableOn w Ω volume :=
    Measure.integrableOn_of_bounded hfinite hw.aestronglyMeasurable
      (Eventually.of_forall hwB)
  have hvInt : Integrable v volume := (integrable_indicator_iff hΩ).2 hwInt
  refine ⟨v, hv, hvInt, ?_, hvZero, ?_⟩
  · filter_upwards [ae_restrict_mem hΩ, h.ae_eq_mk, hB] with x hxΩ hxg hxB
    change u x = g x at hxg
    have hxS : x ∈ S := by
      change ‖g x‖ ≤ (B : ℝ)
      rw [← hxg]
      exact hxB
    change Ω.indicator (S.indicator g) x = u x
    rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxS]
    exact hxg.symm
  · intro x
    by_cases hx : x ∈ Ω
    · change ‖Ω.indicator w x‖ ≤ (B : ℝ)
      rw [Set.indicator_of_mem hx]
      exact hwB x
    · rw [hvZero x hx, norm_zero]
      exact B.coe_nonneg

theorem exists_bounded_unitBall_representative {n m : ℕ}
    (u : Vec n → Vec m) (B : ℝ≥0) :
    let Ω := Metric.ball (0 : Vec n) 1
    AEStronglyMeasurable u (volume.restrict Ω) →
    (∀ᵐ x ∂volume.restrict Ω, ‖u x‖ ≤ (B : ℝ)) →
    ∃ v : Vec n → Vec m,
      AEStronglyMeasurable v volume ∧
      Integrable v volume ∧
      v =ᵐ[volume.restrict Ω] u ∧
      (∀ x ∉ Ω, v x = 0) ∧
      (∀ x, ‖v x‖ ≤ (B : ℝ)) := by
  intro Ω hu hB
  obtain ⟨v, hv, hi, he, hz, hb⟩ :=
    exists_stronglyMeasurable_bounded_unitBall_representative u B hu hB
  exact ⟨v, hv.aestronglyMeasurable, hi, he, hz, hb⟩

end Schauder
