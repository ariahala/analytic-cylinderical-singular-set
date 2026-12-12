module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

public section

open MeasureTheory Set
open scoped Interval

namespace Schauder

theorem heat_short_scale_integral {α h : ℝ} (ha : 0 < α) (hh : 0 < h) :
    (∫ t : ℝ in (0 : ℝ)..h ^ (2 : ℕ), t ^ (α / 2 - 1)) = (2 / α) * h ^ α := by
  have hexp : -1 < α / 2 - 1 := by linarith
  have hα : α / 2 ≠ 0 := ne_of_gt (by positivity)
  have hpow : (h ^ (2 : ℕ)) ^ (α / 2) = h ^ α := by
    have he : (↑(2 : ℕ) : ℝ) * (α / 2) = α := by norm_num; ring
    rw [← Real.rpow_natCast_mul hh.le, he]
  rw [integral_rpow (Or.inl hexp), show α / 2 - 1 + 1 = α / 2 by ring,
    Real.zero_rpow hα, sub_zero, hpow]
  field_simp [ne_of_gt ha]

theorem heat_long_scale_integral {α h : ℝ} (ha1 : α < 1) (hh : 0 < h) :
    h * (∫ t : ℝ in Set.Ioi (h ^ (2 : ℕ)), t ^ ((α - 3) / 2)) =
      (2 / (1 - α)) * h ^ α := by
  have hexp : (α - 3) / 2 < -1 := by linarith
  have hcut : 0 < h ^ (2 : ℕ) := pow_pos hh _
  have hpow : (h ^ (2 : ℕ)) ^ ((α - 3) / 2 + 1) = h ^ (α - 1) := by
    have he : (↑(2 : ℕ) : ℝ) * ((α - 3) / 2 + 1) = α - 1 := by
      norm_num; ring
    rw [← Real.rpow_natCast_mul hh.le, he]
  have hmul : h * h ^ (α - 1) = h ^ α := by
    calc
      h * h ^ (α - 1) = h ^ (1 : ℝ) * h ^ (α - 1) := by rw [Real.rpow_one]
      _ = h ^ (1 + (α - 1)) := (Real.rpow_add hh _ _).symm
      _ = h ^ α := by rw [show 1 + (α - 1) = α by ring]
  have hd : (α - 3) / 2 + 1 ≠ 0 := by linarith
  have h₁ : 1 - α ≠ 0 := ne_of_gt (sub_pos.mpr ha1)
  rw [integral_Ioi_rpow_of_lt hexp hcut, hpow, ← mul_div_assoc, mul_neg, hmul]
  apply (div_eq_iff hd).2
  field_simp [h₁]; ring

theorem heat_increment_integral_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E} {α h C : ℝ} (ha : 0 < α) (ha1 : α < 1) (hh : 0 < h)
    (_hC : 0 ≤ C) (hF : IntegrableOn F (Ioi (0 : ℝ)))
    (hshort : ∀ t ∈ Ioc (0 : ℝ) (h ^ (2 : ℕ)), ‖F t‖ ≤ C * t ^ (α / 2 - 1))
    (hlong : ∀ t ∈ Ioi (h ^ (2 : ℕ)), ‖F t‖ ≤ C * h * t ^ ((α - 3) / 2)) :
    ‖∫ t in Ioi (0 : ℝ), F t‖ ≤ (2 / α + 2 / (1 - α)) * C * h ^ α := by
  let b : ℝ := h ^ (2 : ℕ)
  have hb : 0 < b := pow_pos hh _
  have hsplit : Ioc (0 : ℝ) b ∪ Ioi b = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact hb.trans ht
    · intro ht
      rcases le_or_gt t b with htb | hbt
      · exact Or.inl ⟨ht, htb⟩
      · exact Or.inr hbt
  have hdisj : Disjoint (Ioc (0 : ℝ) b) (Ioi b) :=
    Set.disjoint_left.2 fun _ ht₁ ht₂ => (not_lt_of_ge ht₁.2) ht₂
  have hFs : IntegrableOn F (Ioc (0 : ℝ) b) :=
    hF.mono_set fun _ ht => ht.1
  have hFl : IntegrableOn F (Ioi b) :=
    hF.mono_set fun _ ht => hb.trans ht

  have hs_value :
      (∫ t in Ioc (0 : ℝ) b, t ^ (α / 2 - 1)) = (2 / α) * h ^ α := by
    rw [← intervalIntegral.integral_of_le hb.le]
    exact heat_short_scale_integral ha hh
  have hl_value :
      h * (∫ t in Ioi b, t ^ ((α - 3) / 2)) = (2 / (1 - α)) * h ^ α :=
    heat_long_scale_integral ha1 hh
  -- A nonintegrable function has integral zero, whereas these scalar values are positive.
  have hpow_pos : 0 < h ^ α := Real.rpow_pos_of_pos hh α
  have hs_int : Integrable (fun t : ℝ => t ^ (α / 2 - 1))
      (volume.restrict (Ioc 0 b)) := by
    by_contra hn
    rw [integral_undef hn] at hs_value
    exact (ne_of_gt (mul_pos (div_pos (by norm_num) ha) hpow_pos)) hs_value.symm
  have hl_int : Integrable (fun t : ℝ => t ^ ((α - 3) / 2))
      (volume.restrict (Ioi b)) := by
    by_contra hn
    rw [integral_undef hn, mul_zero] at hl_value
    exact (ne_of_gt (mul_pos (div_pos (by norm_num) (sub_pos.mpr ha1)) hpow_pos))
      hl_value.symm

  have bound {s : Set ℝ} (hs : MeasurableSet s) (hFi : IntegrableOn F s)
      {g : ℝ → ℝ} (hg : IntegrableOn g s) (hle : ∀ t ∈ s, ‖F t‖ ≤ g t) :
      ‖∫ t in s, F t‖ ≤ ∫ t in s, g t := by
    refine (norm_integral_le_integral_norm F).trans ?_
    have hFi' : Integrable F (volume.restrict s) := hFi
    apply integral_mono_ae hFi'.norm hg
    filter_upwards [ae_restrict_mem hs] with t ht
    exact hle t ht
  have hs_bound :
      ‖∫ t in Ioc (0 : ℝ) b, F t‖ ≤ C * ((2 / α) * h ^ α) := by
    have hle := bound measurableSet_Ioc hFs (hs_int.const_mul C) hshort
    simpa only [integral_const_mul, hs_value] using hle
  have hl_bound :
      ‖∫ t in Ioi b, F t‖ ≤ C * ((2 / (1 - α)) * h ^ α) := by
    have hle := bound measurableSet_Ioi hFl ((hl_int.const_mul h).const_mul C) (by
      intro t ht
      simpa only [mul_assoc] using hlong t ht)
    simpa only [integral_const_mul, hl_value] using hle
  rw [← hsplit, setIntegral_union hdisj measurableSet_Ioi hFs hFl]
  calc
    _ ≤ ‖∫ t in Ioc (0 : ℝ) b, F t‖ + ‖∫ t in Ioi b, F t‖ := norm_add_le _ _
    _ ≤ C * ((2 / α) * h ^ α) + C * ((2 / (1 - α)) * h ^ α) :=
      add_le_add hs_bound hl_bound
    _ = _ := by ring

end Schauder
