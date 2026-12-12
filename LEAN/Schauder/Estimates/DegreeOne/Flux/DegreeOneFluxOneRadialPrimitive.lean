import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Schauder

open Filter MeasureTheory Set
open scoped Interval NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem one_radial_intervalIntegrable_rpow_mul {a b α A : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fun t : ℝ => A * t ^ (α - 1)) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (r := α - 1) (by linarith)).const_mul _

private theorem one_radial_integral_rpow_mul {a b α A : ℝ} (hα : 0 < α) :
    (∫ t in a..b, A * t ^ (α - 1)) = A / α * (b ^ α - a ^ α) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < α - 1)),
    sub_add_cancel]
  ring

omit [NormedSpace ℝ E] in
theorem one_radial_intervalIntegrable_density {α A : ℝ} (hα : 0 < α) {G : ℝ → E}
    (hG : AEStronglyMeasurable G volume)
    (hsize : ∀ t ∈ Ioc (0 : ℝ) 1, ‖G t‖ ≤ A * t ^ (α - 1)) :
    IntervalIntegrable G volume 0 1 := by
  apply (one_radial_intervalIntegrable_rpow_mul (A := A) hα).mono_fun' hG.restrict
  change ∀ᵐ t ∂volume.restrict (Set.uIoc 0 1), ‖G t‖ ≤ A * t ^ (α - 1)
  rw [uIoc_of_le zero_le_one, ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall hsize

private theorem one_radial_norm_integral_le {α A a b : ℝ} (hα : 0 < α)
    (hab : a ≤ b) {G : ℝ → E} (hsize : ∀ t ∈ Ioc a b, ‖G t‖ ≤ A * t ^ (α - 1)) :
    ‖∫ t in a..b, G t‖ ≤ A / α * (b ^ α - a ^ α) := by
  rw [← one_radial_integral_rpow_mul hα]
  exact intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hsize)
    (one_radial_intervalIntegrable_rpow_mul hα)

theorem one_radial_primitive_size {α A r : ℝ} (hα : 0 < α) (hr : r ∈ Icc (0 : ℝ) 1)
    {G : ℝ → E} (hsize : ∀ t ∈ Ioc (0 : ℝ) 1, ‖G t‖ ≤ A * t ^ (α - 1)) :
    ‖∫ t in (0 : ℝ)..r, G t‖ ≤ A / α * r ^ α := by
  simpa only [Real.zero_rpow hα.ne', sub_zero] using
    one_radial_norm_integral_le hα hr.1 (G := G) (fun t ht => hsize t ⟨ht.1, ht.2.trans hr.2⟩)

private theorem one_radial_rpow_sub_le {α a b : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ α - a ^ α ≤ (b - a) ^ α := by
  have h := NNReal.rpow_add_le_add_rpow (⟨a, ha⟩ : ℝ≥0) ⟨b - a, sub_nonneg.mpr hab⟩ hα hα₁
  have h' : (a + (b - a)) ^ α ≤ a ^ α + (b - a) ^ α := by
    exact_mod_cast h
  rw [show a + (b - a) = b by ring] at h'
  linarith

theorem one_radial_primitive_radial_increment {α A r s : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hA : 0 ≤ A) (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    {G : ℝ → E} (hG : IntervalIntegrable G volume 0 1)
    (hsize : ∀ t ∈ Ioc (0 : ℝ) 1, ‖G t‖ ≤ A * t ^ (α - 1)) :
    ‖(∫ t in (0 : ℝ)..r, G t) - (∫ t in (0 : ℝ)..s, G t)‖ ≤ A / α * |r - s| ^ α := by
  suffices h : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      ‖(∫ t in (0 : ℝ)..b, G t) - (∫ t in (0 : ℝ)..a, G t)‖ ≤ A / α * (b - a) ^ α by
    rcases le_total s r with hsr | hrs
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hsr)] using h s r hs hr hsr
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrs)]
      exact h r s hr hs hrs
  intro a b ha hb hab
  have hi₀a : IntervalIntegrable G volume 0 a := by
    apply hG.mono_set'
    rw [uIoc_of_le ha.1, uIoc_of_le zero_le_one]
    exact Ioc_subset_Ioc le_rfl ha.2
  have hiab : IntervalIntegrable G volume a b := by
    apply hG.mono_set'
    rw [uIoc_of_le hab, uIoc_of_le zero_le_one]
    exact Ioc_subset_Ioc ha.1 hb.2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀a hiab, add_sub_cancel_left]
  exact (one_radial_norm_integral_le hα hab (fun t ht => hsize t ⟨ha.1.trans_lt ht.1,
    ht.2.trans hb.2⟩)).trans (mul_le_mul_of_nonneg_left
      (one_radial_rpow_sub_le hα.le hα₁ ha.1 hab) (div_nonneg hA hα.le))

end Schauder
