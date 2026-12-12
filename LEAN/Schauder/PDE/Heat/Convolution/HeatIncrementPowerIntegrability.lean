import Schauder.PDE.Heat.Kernel.HeatScaleIntegral

open Set Filter MeasureTheory
open scoped NNReal Interval BigOperators

namespace Schauder

theorem integrableOn_heat_increment_of_power_bounds
    {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E} {α h C : ℝ} (ha : 0 < α) (ha1 : α < 1) (hh : 0 < h)
    (hFm : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ))))
    (hshort : ∀ t ∈ Ioc (0 : ℝ) (h ^ (2 : ℕ)), ‖F t‖ ≤ C * t ^ (α / 2 - 1))
    (hlong : ∀ t ∈ Ioi (h ^ (2 : ℕ)), ‖F t‖ ≤ C * h * t ^ ((α - 3) / 2)) :
    IntegrableOn F (Ioi (0 : ℝ)) := by
  have hshort_subset : Ioc (0 : ℝ) (h ^ (2 : ℕ)) ⊆ Ioi 0 := fun _ ht => ht.1
  have hlong_subset : Ioi (h ^ (2 : ℕ)) ⊆ Ioi 0 :=
    fun _ ht => lt_of_le_of_lt (sq_nonneg h) ht
  have hsplit : Ioc (0 : ℝ) (h ^ (2 : ℕ)) ∪ Ioi (h ^ (2 : ℕ)) = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact lt_of_le_of_lt (sq_nonneg h) ht
    · intro ht
      rcases le_or_gt t (h ^ (2 : ℕ)) with hle | hgt
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr hgt
  have hs_value :
      (∫ t : ℝ in Ioc (0 : ℝ) (h ^ (2 : ℕ)), t ^ (α / 2 - 1)) =
        (2 / α) * h ^ α := by
    rw [← intervalIntegral.integral_of_le (sq_nonneg h)]
    exact heat_short_scale_integral ha hh
  have hl_value :
      h * (∫ t : ℝ in Ioi (h ^ (2 : ℕ)), t ^ ((α - 3) / 2)) =
        (2 / (1 - α)) * h ^ α :=
    heat_long_scale_integral ha1 hh
  have hs_pos : 0 < (2 / α) * h ^ α := by positivity
  have hl_pos : 0 < (2 / (1 - α)) * h ^ α := by
    have hden : 0 < 1 - α := sub_pos.mpr ha1
    positivity
  have hs_int : Integrable (fun t : ℝ => t ^ (α / 2 - 1))
      (volume.restrict (Ioc (0 : ℝ) (h ^ (2 : ℕ)))) := by
    by_contra hn
    rw [integral_undef hn] at hs_value
    exact (ne_of_gt hs_pos) hs_value.symm
  have hl_int : Integrable (fun t : ℝ => t ^ ((α - 3) / 2))
      (volume.restrict (Ioi (h ^ (2 : ℕ)))) := by
    by_contra hn
    rw [integral_undef hn, mul_zero] at hl_value
    exact (ne_of_gt hl_pos) hl_value.symm
  have hs_majorant : Integrable (fun t : ℝ => C * t ^ (α / 2 - 1))
      (volume.restrict (Ioc (0 : ℝ) (h ^ (2 : ℕ)))) :=
    hs_int.const_mul C
  have hl_majorant : Integrable (fun t : ℝ => C * h * t ^ ((α - 3) / 2))
      (volume.restrict (Ioi (h ^ (2 : ℕ)))) :=
    hl_int.const_mul (C * h)
  have hFm_short :
      AEStronglyMeasurable F (volume.restrict (Ioc (0 : ℝ) (h ^ (2 : ℕ)))) :=
    hFm.mono_measure (Measure.restrict_mono_set volume hshort_subset)
  have hFm_long :
      AEStronglyMeasurable F (volume.restrict (Ioi (h ^ (2 : ℕ)))) :=
    hFm.mono_measure (Measure.restrict_mono_set volume hlong_subset)
  have hs_ae : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (h ^ (2 : ℕ))),
      ‖F t‖ ≤ C * t ^ (α / 2 - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hshort t ht
  have hl_ae : ∀ᵐ t ∂volume.restrict (Ioi (h ^ (2 : ℕ))),
      ‖F t‖ ≤ C * h * t ^ ((α - 3) / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hlong t ht
  have hsF : IntegrableOn F (Ioc (0 : ℝ) (h ^ (2 : ℕ))) :=
    hs_majorant.mono' hFm_short hs_ae
  have hlF : IntegrableOn F (Ioi (h ^ (2 : ℕ))) :=
    hl_majorant.mono' hFm_long hl_ae
  rw [← hsplit]
  exact hsF.union hlF

end Schauder
