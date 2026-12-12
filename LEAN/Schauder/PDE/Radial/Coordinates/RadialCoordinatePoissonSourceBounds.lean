import Schauder.PDE.Radial.Lifting.RadialHolderLift
import Schauder.PDE.Interior.Poisson.WeakPoissonCoordinateProduct

namespace Schauder

open scoped NNReal ENNReal

/-- Multiplying a radially vanishing Hölder remainder by a normalized scalar
evaluation and adding twice a Hölder derivative gives dimension-independent
Hölder and pointwise bounds. -/
theorem radialCoordinate_poissonSource_bounds
    {E X F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (P : E →L[ℝ] X) (ℓ : X →L[ℝ] ℝ)
    (hP : ‖P‖ ≤ 1) (hℓ : ‖ℓ‖ ≤ 1)
    {α K M L N : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {H d : E → F} (hH : HolderOnWith K α H S) (hd : HolderOnWith L α d S)
    (hradius : ∀ x ∈ S, ‖P x‖ ≤ 1)
    (hgrowth : ∀ x ∈ S, ‖H x‖ ≤ (M : ℝ) * ‖P x‖ ^ (α : ℝ))
    (hbounded : ∀ x ∈ S, ‖d x‖ ≤ (N : ℝ)) :
    let Q (x : E) := (ℓ (P x) / ‖P x‖) • H x + (2 : ℝ) • d x
    HolderOnWith (K + 2 * M + 2 * L) α Q S ∧
      ∀ x ∈ S, ‖Q x‖ ≤ (M : ℝ) + 2 * (N : ℝ) := by
  have hαpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hαle : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  have holder_iff (C : ℝ≥0) (f : E → F) :
      HolderOnWith C α f S ↔
        ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ (C : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    first
    | rw [holderOnWith_iff_dist_le]
      simp only [dist_eq_norm]
    | have hdist (x y : E) :
          edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y ^ (α : ℝ) ↔
            ‖f x - f y‖ ≤ (C : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
        simp only [edist_nndist]
        rw [← ENNReal.coe_rpow_of_nonneg _ hαpos.le, ← ENNReal.coe_mul,
          ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
        simp only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, dist_eq_norm]
      constructor
      · intro hf x hx y hy
        apply (hdist x y).mp
        first | exact hf hx hy | exact hf x hx y hy
      · intro hf x hx y hy
        exact (hdist x y).mpr (hf x hx y hy)
  let a (x : E) : ℝ := ℓ (P x) / ‖P x‖
  let Q (x : E) : F := a x • H x + (2 : ℝ) • d x
  change HolderOnWith (K + 2 * M + 2 * L) α Q S ∧
    ∀ x ∈ S, ‖Q x‖ ≤ (M : ℝ) + 2 * (N : ℝ)
  have hℓ_apply (z : X) : |ℓ z| ≤ ‖z‖ := calc
    |ℓ z| = ‖ℓ z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖ℓ‖ * ‖z‖ := ℓ.le_opNorm z
    _ ≤ ‖z‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hℓ (norm_nonneg z)
  have ha (x : E) : |a x| ≤ 1 := by
    by_cases hx : P x = 0
    · simp [a, hx]
    · have hr := norm_pos_iff.mpr hx
      dsimp only [a]
      rw [abs_div, abs_of_pos hr]
      exact (div_le_iff₀ hr).2 (by simpa only [one_mul] using hℓ_apply (P x))
  have ha_mul (x : E) : a x * ‖P x‖ = ℓ (P x) := by
    by_cases hx : P x = 0
    · simp [a, hx]
    · exact div_mul_cancel₀ _ (norm_pos_iff.mpr hx).ne'
  have hPdiff (x y : E) : ‖P x - P y‖ ≤ ‖x - y‖ := by
    rw [← map_sub]
    exact (P.le_opNorm (x - y)).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (norm_nonneg (x - y)))
  -- In the ordered pair, the angular increment acts on the remainder at x.
  have hangular (x y : E) (hx : x ∈ S) (hxy : ‖P x‖ ≤ ‖P y‖) :
      ‖(a x - a y) • H x‖ ≤ 2 * (M : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    by_cases hr : ‖P x‖ = 0
    · have hzero : H x = 0 := by
        apply norm_eq_zero.mp
        apply le_antisymm _ (norm_nonneg _)
        simpa only [hr, Real.zero_rpow hαpos.ne', mul_zero] using hgrowth x hx
      rw [hzero, smul_zero, norm_zero]
      positivity
    have hrpos : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    have hrad_nonneg := sub_nonneg.mpr hxy
    have hrad : ‖P y‖ - ‖P x‖ ≤ ‖x - y‖ := by
      have h := (abs_norm_sub_norm_le (P x) (P y)).trans (hPdiff x y)
      rw [abs_sub_comm ‖P x‖ ‖P y‖, abs_of_nonneg hrad_nonneg] at h
      exact h
    have hlinear : |ℓ (P x) - ℓ (P y)| ≤ ‖x - y‖ := by
      rw [← map_sub]
      exact (hℓ_apply (P x - P y)).trans (hPdiff x y)
    have htwo : |a x - a y| ≤ 2 := calc
      |a x - a y| ≤ |a x| + |a y| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (a x) (a y)
      _ ≤ 2 := by linarith only [ha x, ha y]
    have hscaled : |a x - a y| * ‖P x‖ ≤ 2 * ‖x - y‖ := calc
      |a x - a y| * ‖P x‖ = |(a x - a y) * ‖P x‖| := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg (P x))]
      _ = |(ℓ (P x) - ℓ (P y)) + a y * (‖P y‖ - ‖P x‖)| := by
        rw [sub_mul, ha_mul x, ← ha_mul y]
        apply congrArg abs
        ring
      _ ≤ |ℓ (P x) - ℓ (P y)| + |a y * (‖P y‖ - ‖P x‖)| := by
        simpa only [Real.norm_eq_abs] using
          norm_add_le (ℓ (P x) - ℓ (P y)) (a y * (‖P y‖ - ‖P x‖))
      _ ≤ 2 * ‖x - y‖ := by
        rw [abs_mul, abs_of_nonneg hrad_nonneg]
        have ht : |a y| * (‖P y‖ - ‖P x‖) ≤ ‖x - y‖ := calc
          _ ≤ 1 * (‖P y‖ - ‖P x‖) := mul_le_mul_of_nonneg_right (ha y) hrad_nonneg
          _ ≤ ‖x - y‖ := by simpa only [one_mul] using hrad
        linarith only [hlinear, ht]
    have hclose : |a x - a y| ≤ 2 * (‖x - y‖ / ‖P x‖) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hrpos).2 hscaled
    have hmin : |a x - a y| ≤ 2 * min 1 (‖x - y‖ / ‖P x‖) := by
      rcases le_total (‖x - y‖ / ‖P x‖) 1 with h | h
      · simpa only [min_eq_right h] using hclose
      · simpa only [min_eq_left h, mul_one] using htwo
    have hfactor : 0 ≤ 2 * min 1 (‖x - y‖ / ‖P x‖) :=
      mul_nonneg (by norm_num)
        (le_min zero_le_one (div_nonneg (norm_nonneg _) hrpos.le))
    calc
      ‖(a x - a y) • H x‖ = |a x - a y| * ‖H x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (2 * min 1 (‖x - y‖ / ‖P x‖)) * ‖H x‖ :=
        mul_le_mul_of_nonneg_right hmin (norm_nonneg _)
      _ ≤ (2 * min 1 (‖x - y‖ / ‖P x‖)) * ((M : ℝ) * ‖P x‖ ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (hgrowth x hx) hfactor
      _ = (2 * (M : ℝ)) * (‖P x‖ ^ (α : ℝ) * min 1 (‖x - y‖ / ‖P x‖)) := by ring
      _ ≤ 2 * (M : ℝ) * ‖x - y‖ ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left
          (rpow_mul_min_one_div_le hαpos.le hαle hrpos (norm_nonneg (x - y)))
          (mul_nonneg (by norm_num) M.coe_nonneg)
  have hprod_ordered (x y : E) (hx : x ∈ S) (hy : y ∈ S) (hxy : ‖P x‖ ≤ ‖P y‖) :
      ‖a x • H x - a y • H y‖ ≤ ((K : ℝ) + 2 * (M : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by
    have hsplit : a x • H x - a y • H y = (a x - a y) • H x + a y • (H x - H y) := by
      simp only [sub_smul, smul_sub]
      abel
    have hinc : ‖a y • (H x - H y)‖ ≤ (K : ℝ) * ‖x - y‖ ^ (α : ℝ) := calc
      ‖a y • (H x - H y)‖ = |a y| * ‖H x - H y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖H x - H y‖ := mul_le_mul_of_nonneg_right (ha y) (norm_nonneg _)
      _ ≤ (K : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
        simpa only [one_mul] using (holder_iff K H).mp hH x hx y hy
    rw [hsplit]
    calc
      _ ≤ ‖(a x - a y) • H x‖ + ‖a y • (H x - H y)‖ := norm_add_le _ _
      _ ≤ 2 * (M : ℝ) * ‖x - y‖ ^ (α : ℝ) + (K : ℝ) * ‖x - y‖ ^ (α : ℝ) :=
        add_le_add (hangular x y hx hxy) hinc
      _ = ((K : ℝ) + 2 * (M : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by ring
  have htwo_nonneg : (0 : ℝ) ≤ 2 := by norm_num
  constructor
  · apply (holder_iff (K + 2 * M + 2 * L) Q).mpr
    intro x hx y hy
    have hprod :
        ‖a x • H x - a y • H y‖ ≤ ((K : ℝ) + 2 * (M : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by
      rcases le_total ‖P x‖ ‖P y‖ with hxy | hyx
      · exact hprod_ordered x y hx hy hxy
      · rw [norm_sub_rev (a x • H x) (a y • H y), norm_sub_rev x y]
        exact hprod_ordered y x hy hx hyx
    have hdinc : ‖(2 : ℝ) • (d x - d y)‖ ≤ 2 * ((L : ℝ) * ‖x - y‖ ^ (α : ℝ)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htwo_nonneg]
      exact mul_le_mul_of_nonneg_left ((holder_iff L d).mp hd x hx y hy) htwo_nonneg
    have hsplit : Q x - Q y = (a x • H x - a y • H y) + (2 : ℝ) • (d x - d y) := by
      simp only [Q, smul_sub]
      abel
    rw [hsplit]
    calc
      _ ≤ ‖a x • H x - a y • H y‖ + ‖(2 : ℝ) • (d x - d y)‖ := norm_add_le _ _
      _ ≤ ((K : ℝ) + 2 * (M : ℝ)) * ‖x - y‖ ^ (α : ℝ) +
          2 * ((L : ℝ) * ‖x - y‖ ^ (α : ℝ)) := add_le_add hprod hdinc
      _ = ((K + 2 * M + 2 * L : ℝ≥0) : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
        push_cast
        ring
  · intro x hx
    have hHx : ‖H x‖ ≤ (M : ℝ) := calc
      ‖H x‖ ≤ (M : ℝ) * ‖P x‖ ^ (α : ℝ) := hgrowth x hx
      _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (norm_nonneg _) (hradius x hx) hαpos.le) M.coe_nonneg
      _ = (M : ℝ) := mul_one _
    have hprod : ‖a x • H x‖ ≤ (M : ℝ) := calc
      ‖a x • H x‖ = |a x| * ‖H x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖H x‖ := mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)
      _ ≤ (M : ℝ) := by simpa only [one_mul] using hHx
    have hdx : ‖(2 : ℝ) • d x‖ ≤ 2 * (N : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htwo_nonneg]
      exact mul_le_mul_of_nonneg_left (hbounded x hx) htwo_nonneg
    exact (norm_add_le _ _).trans (add_le_add hprod hdx)

end Schauder
