import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-!
# Quantitative cutoffs for the interior estimate in Proposition 4.4
-/

namespace Schauder

open Metric Set
open scoped ContDiff Gradient Laplacian NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem exists_norm_and_holderWith_of_hasCompactSupport {α : ℝ≥0} (hα : α ≤ 1)
    {g : E → F} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∃ C : ℝ≥0, (∀ y, ‖g y‖ ≤ C) ∧ HolderWith C α g := by
  obtain ⟨M, hM⟩ := hg.continuous.norm.bounded_above_of_compact_support hgc.norm
  obtain ⟨L, hL⟩ := (hg.continuous_fderiv one_ne_zero).norm.bounded_above_of_compact_support
    (hgc.fderiv ℝ).norm
  simp only [norm_norm] at hM hL
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hMg (y : E) : ‖g y‖ ≤ M.toNNReal := by
    rw [Real.coe_toNNReal _ hM0]
    exact hM y
  have hLg (y : E) : ‖fderiv ℝ g y‖ ≤ L.toNNReal := by
    rw [Real.coe_toNNReal _ hL0]
    exact hL y
  refine ⟨L.toNNReal + 2 * M.toNNReal, fun y => (hMg y).trans ?_,
    TauCeti.holderWith_of_norm_le_of_norm_fderiv_le hα (hg.differentiable one_ne_zero) hMg hLg⟩
  push_cast
  linarith only [M.toNNReal.coe_nonneg, L.toNNReal.coe_nonneg]

/-- For the zeroth, first, and second order profiles of a fixed cutoff, scaling by a
radius at most one increases both bounds by at most the inverse cube of the radius. -/
private theorem norm_and_holderWith_of_dilated_profile {α C : ℝ≥0} (hα : α ≤ 1)
    {g : E → F} (hsize : ∀ y, ‖g y‖ ≤ C) (hhold : HolderWith C α g)
    (x : E) {r : ℝ≥0} (hr : 0 < r) (hr₁ : r ≤ 1) {p : ℕ} (hp : p ≤ 2) :
    let v := fun y : E => ((r : ℝ)⁻¹) ^ p • g ((r : ℝ)⁻¹ • (y - x))
    (∀ y, ‖v y‖ ≤ ((C / r ^ 3 : ℝ≥0) : ℝ)) ∧ HolderWith (C / r ^ 3) α v := by
  let c : ℝ := (r : ℝ)⁻¹
  have hr_pos : 0 < (r : ℝ) := hr
  have hr_le : (r : ℝ) ≤ 1 := hr₁
  have hc : 1 ≤ c := by
    dsimp only [c]
    exact one_le_inv₀ hr_pos |>.mpr hr_le
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hcap : c ^ (α : ℝ) ≤ c := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hc (show (α : ℝ) ≤ 1 from hα)
  have hcoef : ((C / r ^ 3 : ℝ≥0) : ℝ) = C * c ^ 3 := by
    rw [NNReal.coe_div, NNReal.coe_pow, div_eq_mul_inv, ← inv_pow]
  have hpow : c ^ p * c ≤ c ^ 3 := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hc (by omega)
  have hdist (y z : E) : dist (c • (y - x)) (c • (z - x)) = c * dist y z := by
    simp only [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hc0]
  change (∀ y, ‖c ^ p • g (c • (y - x))‖ ≤ ((C / r ^ 3 : ℝ≥0) : ℝ)) ∧
    HolderWith (C / r ^ 3) α (fun y : E => c ^ p • g (c • (y - x)))
  refine ⟨fun y => ?_, holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun y _ z _ => ?_⟩
  · rw [hcoef, norm_smul, Real.norm_of_nonneg (pow_nonneg hc0 _)]
    calc
      _ ≤ c ^ p * C := mul_le_mul_of_nonneg_left (hsize _) (pow_nonneg hc0 _)
      _ = C * c ^ p := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (by omega)) C.coe_nonneg
  · have h := hhold.dist_le (c • (y - x)) (c • (z - x))
    rw [hdist, Real.mul_rpow hc0 dist_nonneg] at h
    rw [hcoef, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg hc0 _)]
    calc
      _ ≤ c ^ p * (C * (c ^ (α : ℝ) * dist y z ^ (α : ℝ))) := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left h (pow_nonneg hc0 _)
      _ = C * (c ^ p * c ^ (α : ℝ)) * dist y z ^ (α : ℝ) := by ring
      _ ≤ C * (c ^ p * c) * dist y z ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap (pow_nonneg hc0 _)) C.coe_nonneg)
          (Real.rpow_nonneg dist_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow C.coe_nonneg)
        (Real.rpow_nonneg dist_nonneg _)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A cutoff on a ball of radius `r ≤ 1` equals one on the concentric half-radius ball.
Its value, gradient, and Laplacian have global sup and Hölder bounds by a common multiple
of `r⁻³`. The constant is independent of the centre and radius. -/
theorem exists_superlinearInterior_cutoff (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ (x : V) {r : ℝ≥0}, 0 < r → r ≤ 1 →
      ∃ ζ : V → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ y, ζ y ∈ Icc 0 1) ∧
        EqOn ζ 1 (ball x ((r : ℝ) / 2)) ∧ tsupport ζ ⊆ ball x r ∧
        (∀ y, ‖ζ y‖ ≤ ((C / r ^ 3 : ℝ≥0) : ℝ) ∧
          ‖∇ ζ y‖ ≤ ((C / r ^ 3 : ℝ≥0) : ℝ) ∧ ‖Δ ζ y‖ ≤ ((C / r ^ 3 : ℝ≥0) : ℝ)) ∧
        HolderWith (C / r ^ 3) α ζ ∧ HolderWith (C / r ^ 3) α (∇ ζ) ∧
        HolderWith (C / r ^ 3) α (Δ ζ) := by
  let φ : ContDiffBump (0 : V) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hφ : ContDiff ℝ ∞ (φ : V → ℝ) := φ.contDiff
  let J := (InnerProductSpace.toDual ℝ V).symm
  have hgrad : ContDiff ℝ 1 (∇ (φ : V → ℝ)) :=
    J.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hφ.fderiv_right (by simp))
  have hgradc : HasCompactSupport (∇ (φ : V → ℝ)) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left (map_zero J)
  obtain ⟨C₀, hs₀, hh₀⟩ :=
    exists_norm_and_holderWith_of_hasCompactSupport hα (hφ.of_le (by simp)) φ.hasCompactSupport
  obtain ⟨C₁, hs₁, hh₁⟩ := exists_norm_and_holderWith_of_hasCompactSupport hα hgrad hgradc
  obtain ⟨C₂, hs₂, hh₂⟩ :=
    exists_norm_and_holderWith_of_hasCompactSupport hα (hφ.laplacian (by simp)) φ.hasCompactSupport.laplacian
  let C := max (max C₀ C₁) C₂
  have hC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁ : C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC₂ : C₂ ≤ C := le_max_right _ _
  refine ⟨C, fun x r hr hr₁ => ?_⟩
  let c : ℝ := (r : ℝ)⁻¹
  have hr_pos : 0 < (r : ℝ) := hr
  have hc : 0 < c := inv_pos.mpr hr_pos
  let ζ := fun y : V => φ (c • (y - x))
  have harg : ContDiff ℝ ∞ (fun y : V => c • (y - x)) := by fun_prop
  have harg_norm (y : V) : ‖c • (y - x)‖ = dist y x / (r : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, dist_eq_norm, div_eq_inv_mul]
  have hone : EqOn ζ 1 (ball x ((r : ℝ) / 2)) := by
    intro y hy
    apply φ.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, harg_norm]
    change dist y x / (r : ℝ) ≤ 1 / 2
    apply (div_le_iff₀ hr_pos).mpr
    have hy' := mem_ball.mp hy
    linarith only [hy']
  have hsupp : tsupport ζ ⊆ ball x r := by
    have hpre : tsupport ζ ⊆ (fun y : V => c • (y - x)) ⁻¹' tsupport (φ : V → ℝ) :=
      tsupport_comp_subset_preimage (φ : V → ℝ) harg.continuous
    intro y hy
    have hy' := hpre hy
    rw [mem_preimage, φ.tsupport_eq, mem_closedBall_zero_iff, harg_norm] at hy'
    change dist y x / (r : ℝ) ≤ 3 / 4 at hy'
    have hd := (div_le_iff₀ hr_pos).mp hy'
    exact mem_ball.mpr (by linarith only [hd, hr_pos])
  have hgrad_shape : ∇ ζ = fun y => c • (∇ (φ : V → ℝ)) (c • (y - x)) := by
    funext y
    simp only [gradient, ζ, fderiv_comp_sub (f := fun z : V => φ (c • z)),
      fderiv_comp_smul, map_smul]
  have hlap_shape : Δ ζ = fun y => c ^ 2 • (Δ (φ : V → ℝ)) (c • (y - x)) := by
    simp only [ζ, sub_eq_add_neg,
      TauCeti.laplacian_comp_add_right (fun z : V => φ (c • z)),
      TauCeti.laplacian_comp_smul_right]
  obtain ⟨hsζ, hhζ⟩ :=
    norm_and_holderWith_of_dilated_profile (C := C) hα (fun y => (hs₀ y).trans
      (show (C₀ : ℝ) ≤ C from hC₀)) (hh₀.mono hC₀)
      x hr hr₁ (p := 0) (by decide)
  obtain ⟨hsg, hhg⟩ :=
    norm_and_holderWith_of_dilated_profile (C := C) hα (fun y => (hs₁ y).trans
      (show (C₁ : ℝ) ≤ C from hC₁)) (hh₁.mono hC₁)
      x hr hr₁ (p := 1) (by decide)
  obtain ⟨hsl, hhl⟩ :=
    norm_and_holderWith_of_dilated_profile (C := C) hα (fun y => (hs₂ y).trans
      (show (C₂ : ℝ) ≤ C from hC₂)) (hh₂.mono hC₂)
      x hr hr₁ (p := 2) (by decide)
  refine ⟨ζ, hφ.comp harg, fun y => ⟨φ.nonneg, φ.le_one⟩, hone, hsupp, fun y => ?_,
    ?_, ?_, ?_⟩
  · rw [hgrad_shape, hlap_shape]
    exact ⟨by simpa only [ζ, pow_zero, one_smul] using hsζ y,
      by simpa only [c, pow_one] using hsg y, hsl y⟩
  · simpa only [ζ, pow_zero, one_smul] using hhζ
  · simpa only [hgrad_shape, c, pow_one] using hhg
  · simpa only [hlap_shape, c] using hhl

end Schauder
