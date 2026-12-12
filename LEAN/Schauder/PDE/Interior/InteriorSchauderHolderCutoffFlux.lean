import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Schauder.PDE.Interior.InteriorSchauderCutoffGeometry
import Schauder.PDE.Interior.WeakDivergenceCutoffFluxHolder

open Set MeasureTheory
open scoped NNReal

namespace Schauder

/-- A cutoff times one Hölder flux column is compactly supported, integrable,
pointwise bounded, and globally Hölder. -/
theorem holderCutoffFlux_column_data (n m : ℕ) (α L Ba K : ℝ≥0)
    (hα : 0 < α) (hαlt : α < 1)
    (χ : Vec n → ℝ) (hχcompact : HasCompactSupport χ)
    (hχsupport : tsupport χ ⊆ Metric.ball (0 : Vec n) 1)
    (hχlip : LipschitzWith L χ) (hχbound : ∀ x, ‖χ x‖ ≤ 1)
    (a : Vec n → Vec m) (ha : HolderOnWith K α a (Metric.ball (0 : Vec n) 1))
    (habound : ∀ x ∈ Metric.ball (0 : Vec n) 1, ‖a x‖ ≤ (Ba : ℝ)) :
    let F : Vec n → Vec m := fun x => χ x • a x
    HasCompactSupport F ∧ Integrable F ∧
      (∀ x, ‖F x‖ ≤ (Ba : ℝ)) ∧ HolderWith (K + (L + 2) * Ba) α F := by
  let Ω : Set (Vec n) := Metric.ball (0 : Vec n) 1
  let F : Vec n → Vec m := fun x => χ x • a x
  have hχzero : ∀ x ∉ Ω, χ x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hχsupport (subset_closure (show x ∈ Function.support χ from hne)))
  have hαle : (α : ℝ) ≤ 1 := by
    exact_mod_cast hαlt.le
  have hχholder : HolderWith (L + 2) α χ := by
    intro x y
    suffices h : ‖χ x - χ y‖ ≤ ((L + 2 : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) by
      simpa only [edist_dist, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg, dist_eq_norm] using
        ENNReal.ofReal_le_ofReal h
    have hr : 0 ≤ dist x y ^ (α : ℝ) :=
      Real.rpow_nonneg dist_nonneg _
    by_cases hd : dist x y ≤ 1
    · have hpow : dist x y ≤ dist x y ^ (α : ℝ) := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd α.coe_nonneg hαle)
      have hlip : ‖χ x - χ y‖ ≤ (L : ℝ) * dist x y := by
        simpa only [dist_eq_norm] using hχlip.dist_le_mul x y
      have hL : (L : ℝ) ≤ ((L + 2 : ℝ≥0) : ℝ) := by
        exact_mod_cast (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ 2 from zero_le)
          : L ≤ L + 2)
      calc
        ‖χ x - χ y‖ ≤ (L : ℝ) * dist x y := hlip
        _ ≤ (L : ℝ) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left hpow L.coe_nonneg
        _ ≤ ((L + 2 : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right hL hr
    · have hpow : 1 ≤ dist x y ^ (α : ℝ) :=
        Real.one_le_rpow (le_of_lt (lt_of_not_ge hd)) α.coe_nonneg
      have htwo : (2 : ℝ) ≤ ((L + 2 : ℝ≥0) : ℝ) := by
        exact_mod_cast (le_add_of_nonneg_left (show (0 : ℝ≥0) ≤ L from zero_le)
          : (2 : ℝ≥0) ≤ L + 2)
      calc
        ‖χ x - χ y‖ ≤ ‖χ x‖ + ‖χ y‖ := norm_sub_le _ _
        _ ≤ 2 := by
          simpa only [one_add_one_eq_two] using add_le_add (hχbound x) (hχbound y)
        _ ≤ (2 : ℝ) * dist x y ^ (α : ℝ) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2)
        _ ≤ ((L + 2 : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right htwo hr
  have hFholder : HolderWith (K + (L + 2) * Ba) α F :=
    holderWith_cutoff_smul_of_holderOnWith n m Ω α (L + 2) K Ba χ a
      hχholder (fun x _ => hχbound x) hχzero ha habound
  have hsupport : Function.support F ⊆ Function.support χ := by
    intro x hx
    change F x ≠ 0 at hx
    change χ x ≠ 0
    intro hzero
    exact hx (by simp only [F, hzero, zero_smul])
  have htsupport : tsupport F ⊆ tsupport χ := closure_mono hsupport
  have hFcompact : HasCompactSupport F := by
    change IsCompact (tsupport χ) at hχcompact
    change IsCompact (tsupport F)
    exact hχcompact.of_isClosed_subset isClosed_closure htsupport
  have hFbound : ∀ x, ‖F x‖ ≤ (Ba : ℝ) := by
    intro x
    by_cases hx : x ∈ Ω
    · calc
        ‖F x‖ = ‖χ x‖ * ‖a x‖ := norm_smul _ _
        _ ≤ 1 * ‖a x‖ := mul_le_mul_of_nonneg_right (hχbound x) (norm_nonneg _)
        _ ≤ (Ba : ℝ) := by simpa only [one_mul] using habound x hx
    · simpa only [F, hχzero x hx, zero_smul, norm_zero] using Ba.coe_nonneg
  have hFcont : Continuous F := hFholder.continuous hα
  exact ⟨hFcompact, hFcont.integrable_of_hasCompactSupport hFcompact, hFbound, hFholder⟩

end Schauder
