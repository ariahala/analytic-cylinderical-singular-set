module

public import Mathlib

public section

namespace Schauder

/-- Interpolate between the linear bound at small scales and the constant bound
at large scales. -/
theorem rpow_mul_min_one_div_le {α r t : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hr : 0 < r) (ht : 0 ≤ t) :
    r ^ α * min 1 (t / r) ≤ t ^ α := by
  by_cases h : t / r ≤ 1
  · have hratio : 0 ≤ t / r := div_nonneg ht hr.le
    have hpow : t / r ≤ (t / r) ^ α := calc
      t / r = (t / r) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (t / r) ^ α :=
        Real.rpow_le_rpow_of_exponent_ge' hratio h hα hα1
    rw [min_eq_right h]
    calc
      r ^ α * (t / r) ≤ r ^ α * (t / r) ^ α :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr.le _)
      _ = t ^ α := by
        have hrpow : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
        rw [Real.div_rpow ht hr.le]
        field_simp [hrpow]
  · have hratio : 1 ≤ t / r := le_of_lt (lt_of_not_ge h)
    have hrt : r ≤ t := by
      simpa only [one_mul] using (le_div_iff₀ hr).mp hratio
    rw [min_eq_left hratio, mul_one]
    exact Real.rpow_le_rpow hr.le hrt hα

/-- Bound the angular increment of a scalar functional on a sphere after scaling
a vector whose norm is bounded by `C * r ^ α`. -/
theorem holder_angular_increment {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {α r C : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hr : 0 < r) (hC : 0 ≤ C)
    (L : V →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (x z : V) (hx : ‖x‖ = r) (hz : ‖z‖ = r)
    (b : W) (hb : ‖b‖ ≤ C * r ^ α) :
    ‖(L x / r) • b - (L z / r) • b‖ ≤ 2 * C * ‖x - z‖ ^ α := by
  have h_apply (v : V) : |L v| ≤ ‖v‖ := calc
    |L v| = ‖L v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    _ ≤ ‖v‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg v)
  have hdiff : |L x / r - L z / r| = |L x - L z| / r := by
    rw [← sub_div, abs_div, abs_of_pos hr]
  have htwo : |L x / r - L z / r| ≤ 2 := by
    rw [hdiff]
    apply (div_le_iff₀ hr).2
    calc
      |L x - L z| ≤ |L x| + |L z| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (L x) (L z)
      _ ≤ ‖x‖ + ‖z‖ := add_le_add (h_apply x) (h_apply z)
      _ = 2 * r := by rw [hx, hz]; ring
  have hclose : |L x / r - L z / r| ≤ ‖x - z‖ / r := by
    rw [hdiff]
    have hsub : |L x - L z| ≤ ‖x - z‖ := by
      simpa only [map_sub] using h_apply (x - z)
    exact div_le_div_of_nonneg_right hsub hr.le
  have hquot : 0 ≤ ‖x - z‖ / r := div_nonneg (norm_nonneg _) hr.le
  have hmin : |L x / r - L z / r| ≤ 2 * min 1 (‖x - z‖ / r) := by
    rcases le_total (‖x - z‖ / r) 1 with h | h
    · rw [min_eq_right h]
      linarith only [hclose, hquot]
    · simpa only [min_eq_left h, mul_one] using htwo
  have hfactor : 0 ≤ 2 * min 1 (‖x - z‖ / r) :=
    mul_nonneg (by norm_num) (le_min zero_le_one hquot)
  calc
    ‖(L x / r) • b - (L z / r) • b‖ = |L x / r - L z / r| * ‖b‖ := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ (2 * min 1 (‖x - z‖ / r)) * ‖b‖ :=
      mul_le_mul_of_nonneg_right hmin (norm_nonneg b)
    _ ≤ (2 * min 1 (‖x - z‖ / r)) * (C * r ^ α) :=
      mul_le_mul_of_nonneg_left hb hfactor
    _ = (2 * C) * (r ^ α * min 1 (‖x - z‖ / r)) := by ring
    _ ≤ 2 * C * ‖x - z‖ ^ α :=
      mul_le_mul_of_nonneg_left
        (rpow_mul_min_one_div_le hα hα1 hr (norm_nonneg (x - z)))
        (mul_nonneg (by norm_num) hC)

/-- A Hölder bound for normalized scalar evaluations acting on varying vectors. -/
theorem holder_normalized_smul {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {α C D : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (L : V →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (x z : V) (b c : W)
    (hD : ‖x - z‖ ≤ D) (hb : ‖b‖ ≤ C * ‖x‖ ^ α)
    (hbc : ‖b - c‖ ≤ C * D ^ α) :
    ‖(L x / ‖x‖) • b - (L z / ‖z‖) • c‖ ≤ 3 * C * D ^ α := by
  let a (y : V) : ℝ := L y / ‖y‖
  change ‖a x • b - a z • c‖ ≤ 3 * C * D ^ α
  have h_apply (y : V) : |L y| ≤ ‖y‖ := calc
    |L y| = ‖L y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
    _ ≤ ‖y‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg y)
  have ha (y : V) : |a y| ≤ 1 := by
    by_cases hy : y = 0
    · simp [a, hy]
    · have hry : 0 < ‖y‖ := norm_pos_iff.mpr hy
      dsimp only [a]
      rw [abs_div, abs_of_pos hry]
      exact (div_le_iff₀ hry).2 (by simpa only [one_mul] using h_apply y)
  have ha_mul (y : V) : a y * ‖y‖ = L y := by
    by_cases hy : y = 0
    · simp [a, hy]
    · exact div_mul_cancel₀ _ (norm_pos_iff.mpr hy).ne'
  have htwo : |a x - a z| ≤ 2 := calc
    |a x - a z| ≤ |a x| + |a z| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (a x) (a z)
    _ ≤ 2 := by linarith only [ha x, ha z]
  have hangular : ‖(a x - a z) • b‖ ≤ 2 * C * ‖x - z‖ ^ α := by
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hx : x = 0
    · have hxd : ‖x‖ ≤ ‖x - z‖ := by
        rw [hx, norm_zero]
        exact norm_nonneg _
      have hb' : ‖b‖ ≤ C * ‖x - z‖ ^ α :=
        hb.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg x) hxd hα) hC)
      calc
        |a x - a z| * ‖b‖ ≤ 2 * ‖b‖ :=
          mul_le_mul_of_nonneg_right htwo (norm_nonneg b)
        _ ≤ 2 * (C * ‖x - z‖ ^ α) := mul_le_mul_of_nonneg_left hb' (by norm_num)
        _ = 2 * C * ‖x - z‖ ^ α := by ring
    · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsub : |L x - L z| ≤ ‖x - z‖ := by
        simpa only [map_sub] using h_apply (x - z)
      have hnorm : |‖z‖ - ‖x‖| ≤ ‖x - z‖ := by
        rw [abs_sub_comm ‖z‖ ‖x‖]
        exact abs_norm_sub_norm_le x z
      have hscaled : |a x - a z| * ‖x‖ ≤ 2 * ‖x - z‖ := calc
        |a x - a z| * ‖x‖ = |(a x - a z) * ‖x‖| := by
          rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
        _ = |(L x - L z) + a z * (‖z‖ - ‖x‖)| := by
          rw [sub_mul, ha_mul x, ← ha_mul z]
          apply congrArg abs
          ring
        _ ≤ |L x - L z| + |a z * (‖z‖ - ‖x‖)| := by
          simpa only [Real.norm_eq_abs] using
            norm_add_le (L x - L z) (a z * (‖z‖ - ‖x‖))
        _ ≤ 2 * ‖x - z‖ := by
          rw [abs_mul]
          have hzterm : |a z| * |‖z‖ - ‖x‖| ≤ ‖x - z‖ := calc
            |a z| * |‖z‖ - ‖x‖| ≤ 1 * |‖z‖ - ‖x‖| :=
              mul_le_mul_of_nonneg_right (ha z) (abs_nonneg _)
            _ ≤ ‖x - z‖ := by simpa only [one_mul] using hnorm
          linarith only [hsub, hzterm]
      have hclose : |a x - a z| ≤ 2 * (‖x - z‖ / ‖x‖) := by
        rw [← mul_div_assoc]
        exact (le_div_iff₀ hr).2 hscaled
      have hmin : |a x - a z| ≤ 2 * min 1 (‖x - z‖ / ‖x‖) := by
        rcases le_total (‖x - z‖ / ‖x‖) 1 with h | h
        · simpa only [min_eq_right h] using hclose
        · simpa only [min_eq_left h, mul_one] using htwo
      have hfactor : 0 ≤ 2 * min 1 (‖x - z‖ / ‖x‖) :=
        mul_nonneg (by norm_num)
          (le_min zero_le_one (div_nonneg (norm_nonneg _) hr.le))
      calc
        |a x - a z| * ‖b‖ ≤ (2 * min 1 (‖x - z‖ / ‖x‖)) * ‖b‖ :=
          mul_le_mul_of_nonneg_right hmin (norm_nonneg b)
        _ ≤ (2 * min 1 (‖x - z‖ / ‖x‖)) * (C * ‖x‖ ^ α) :=
          mul_le_mul_of_nonneg_left hb hfactor
        _ = (2 * C) * (‖x‖ ^ α * min 1 (‖x - z‖ / ‖x‖)) := by ring
        _ ≤ 2 * C * ‖x - z‖ ^ α :=
          mul_le_mul_of_nonneg_left
            (rpow_mul_min_one_div_le hα hα1 hr (norm_nonneg (x - z)))
            (mul_nonneg (by norm_num) hC)
  have hangularD : ‖(a x - a z) • b‖ ≤ 2 * C * D ^ α :=
    hangular.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg (x - z)) hD hα)
      (mul_nonneg (by norm_num) hC))
  have hradial : ‖a z • (b - c)‖ ≤ C * D ^ α := calc
    ‖a z • (b - c)‖ = |a z| * ‖b - c‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖b - c‖ := mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _)
    _ ≤ C * D ^ α := by simpa only [one_mul] using hbc
  have hsplit : a x • b - a z • c = (a x - a z) • b + a z • (b - c) := by
    simp only [sub_smul, smul_sub]
    abel
  rw [hsplit]
  calc
    ‖(a x - a z) • b + a z • (b - c)‖
        ≤ ‖(a x - a z) • b‖ + ‖a z • (b - c)‖ := norm_add_le _ _
    _ ≤ 2 * C * D ^ α + C * D ^ α := add_le_add hangularD hradial
    _ = 3 * C * D ^ α := by ring

/-- Lift a radial Hölder bound to a bound for normalized scalar evaluations. -/
theorem radial_holder_lift {V W Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y]
    {S : Set Y} {R C α : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (b : ℝ → Y → W) (hb0 : ∀ (y : Y), y ∈ S → b 0 y = 0)
    (hb : ∀ (r : ℝ), r ∈ Set.Ico 0 R → ∀ (s : ℝ), s ∈ Set.Ico 0 R →
      ∀ (y : Y), y ∈ S → ∀ (w : Y), w ∈ S →
        ‖b r y - b s w‖ ≤ C * (|r - s| + ‖y - w‖) ^ α)
    (L : V →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (x z : V) (hx : ‖x‖ < R) (hz : ‖z‖ < R)
    (y w : Y) (hy : y ∈ S) (hw : w ∈ S) :
    ‖(L x / ‖x‖) • b ‖x‖ y - (L z / ‖z‖) • b ‖z‖ w‖ ≤
      3 * C * (‖x - z‖ + ‖y - w‖) ^ α := by
  have hx_mem : ‖x‖ ∈ Set.Ico 0 R := ⟨norm_nonneg x, hx⟩
  have hz_mem : ‖z‖ ∈ Set.Ico 0 R := ⟨norm_nonneg z, hz⟩
  have hzero_mem : (0 : ℝ) ∈ Set.Ico 0 R := ⟨le_rfl, hR⟩
  have hgrowth : ‖b ‖x‖ y‖ ≤ C * ‖x‖ ^ α := by
    simpa only [hb0 y hy, sub_zero, abs_of_nonneg (norm_nonneg x),
      sub_self, norm_zero, add_zero] using hb ‖x‖ hx_mem 0 hzero_mem y hy y hy
  have hbc : ‖b ‖x‖ y - b ‖z‖ w‖ ≤ C * (‖x - z‖ + ‖y - w‖) ^ α :=
    (hb ‖x‖ hx_mem ‖z‖ hz_mem y hy w hw).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (norm_nonneg _))
          (add_le_add (abs_norm_sub_norm_le x z) le_rfl) hα) hC)
  have hD : ‖x - z‖ ≤ ‖x - z‖ + ‖y - w‖ :=
    le_add_of_nonneg_right (norm_nonneg (y - w))
  exact holder_normalized_smul hα hα1 hC L hL x z (b ‖x‖ y) (b ‖z‖ w)
    hD hgrowth hbc

end Schauder
