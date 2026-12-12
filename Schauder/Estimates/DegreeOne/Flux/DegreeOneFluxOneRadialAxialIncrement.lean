import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneRadialPrimitive

namespace Schauder

open Filter MeasureTheory Set
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_one_radial_tail_le {α L δ r : ℝ} (hα₁ : α < 1) (hL : 0 ≤ L)
    (hδ : 0 < δ) (hδr : δ ≤ r) {G : ℝ → E}
    (hsize : ∀ t ∈ Ioc δ r, ‖G t‖ ≤ (L * δ) * t ^ (α - 2)) :
    ‖∫ t in δ..r, G t‖ ≤ L / (1 - α) * δ ^ α := by
  have hzero : (0 : ℝ) ∉ [[δ, r]] := by
    rw [uIcc_of_le hδr]
    exact fun h => hδ.not_ge h.1
  have hi : IntervalIntegrable (fun t : ℝ => (L * δ) * t ^ (α - 2)) volume δ r :=
    (intervalIntegral.intervalIntegrable_rpow (r := α - 2) (Or.inr hzero)).const_mul _
  refine (intervalIntegral.norm_integral_le_of_norm_le hδr (Eventually.of_forall hsize) hi).trans ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, hzero⟩)]
  rw [show α - 2 + 1 = α - 1 by ring]
  have hform : δ * δ ^ (α - 1) = δ ^ α := by
    rw [Real.rpow_sub hδ, Real.rpow_one, ← mul_div_assoc, mul_div_cancel_left₀ _ hδ.ne']
  calc
    _ = (L * δ) * ((δ ^ (α - 1) - r ^ (α - 1)) / (1 - α)) := by
      rw [show α - 1 = -(1 - α) by ring, div_neg, ← neg_div, neg_sub]
    _ ≤ (L * δ) * (δ ^ (α - 1) / (1 - α)) := by
      gcongr
      exact sub_le_self _ (Real.rpow_nonneg (hδ.le.trans hδr) _)
    _ = _ := by
      rw [← mul_div_assoc, mul_assoc, hform]
      ring

theorem one_radial_primitive_axial_increment {α A L δ r : ℝ} (hα : 0 < α)
    (hα₁ : α < 1) (hA : 0 ≤ A) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hr : r ∈ Icc (0 : ℝ) 1)
    {G H : ℝ → E} (hG : IntervalIntegrable G volume 0 1) (hH : IntervalIntegrable H volume 0 1)
    (hsizeG : ∀ t ∈ Ioc (0 : ℝ) 1, ‖G t‖ ≤ A * t ^ (α - 1))
    (hsizeH : ∀ t ∈ Ioc (0 : ℝ) 1, ‖H t‖ ≤ A * t ^ (α - 1))
    (hdiff : ∀ t ∈ Ioc (0 : ℝ) 1, ‖G t - H t‖ ≤ (L * δ) * t ^ (α - 2)) :
    ‖(∫ t in (0 : ℝ)..r, G t) - (∫ t in (0 : ℝ)..r, H t)‖ ≤
      (2 * A / α + L / (1 - α)) * δ ^ α := by
  have hsub : ∀ t ∈ Ioc (0 : ℝ) 1, ‖G t - H t‖ ≤ (2 * A) * t ^ (α - 1) := by
    intro t ht
    calc
      ‖G t - H t‖ ≤ ‖G t‖ + ‖H t‖ := norm_sub_le _ _
      _ ≤ A * t ^ (α - 1) + A * t ^ (α - 1) := add_le_add (hsizeG t ht) (hsizeH t ht)
      _ = _ := by ring
  have hsubr : Set.uIoc 0 r ⊆ Set.uIoc 0 1 := by
    rw [uIoc_of_le hr.1, uIoc_of_le zero_le_one]
    exact Ioc_subset_Ioc le_rfl hr.2
  rw [← intervalIntegral.integral_sub (hG.mono_set' hsubr) (hH.mono_set' hsubr)]
  by_cases hδzero : δ = 0
  · subst δ
    have hzero := intervalIntegral.norm_integral_le_of_norm_le (f := fun t => G t - H t)
      hr.1 (μ := volume) (g := fun _ => 0) (Eventually.of_forall fun t ht => by
        simpa only [mul_zero, zero_mul] using hdiff t ⟨ht.1, ht.2.trans hr.2⟩)
      intervalIntegrable_const
    simpa [Real.zero_rpow hα.ne'] using hzero
  by_cases hrδ : r ≤ δ
  · calc
      _ ≤ (2 * A) / α * r ^ α := one_radial_primitive_size hα hr hsub
      _ ≤ (2 * A) / α * δ ^ α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hr.1 hrδ hα.le) (div_nonneg (by positivity) hα.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (div_nonneg hL (sub_nonneg.mpr hα₁.le))) (Real.rpow_nonneg hδ _)
  have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδzero)
  have hδr : δ ≤ r := le_of_not_ge hrδ
  have hδ₁ : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ, hδr.trans hr.2⟩
  have hi := hG.sub hH
  have hi₁ : IntervalIntegrable (fun t => G t - H t) volume 0 δ := by
    apply hi.mono_set'
    rw [uIoc_of_le hδ, uIoc_of_le zero_le_one]
    exact Ioc_subset_Ioc le_rfl hδ₁.2
  have hi₂ : IntervalIntegrable (fun t => G t - H t) volume δ r := by
    apply hi.mono_set'
    rw [uIoc_of_le hδr, uIoc_of_le zero_le_one]
    exact Ioc_subset_Ioc hδ hr.2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  refine (norm_add_le _ _).trans ((add_le_add (one_radial_primitive_size hα hδ₁ hsub)
    (norm_one_radial_tail_le hα₁ hL hδpos hδr
      fun t ht => hdiff t ⟨hδ.trans_lt ht.1, ht.2.trans hr.2⟩)).trans_eq ?_)
  ring

end Schauder
