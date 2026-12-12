import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPatching
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationRemainderNorms
import Schauder.Estimates.Superlinear.Interior.SuperlinearInteriorLocalization

/-!
# Scaled Hölder norms in the normalized off-spine chart
-/

namespace Schauder.Analyticity

open Set TauCeti
open scoped ENNReal NNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

private theorem dist_spineBase_affine (p x y : SpineBase n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    dist (p + ρ • x) (p + ρ • y) = ρ * dist x y := by
  simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hρ]

/-- Identify the physical patch with the affine image of the normalized ball. -/
theorem spineBase_affine_image_ball (p : SpineBase n) {ρ : ℝ} (hρ : 0 < ρ) (r : ℝ) :
    (fun x => spineBaseChart n (p + ρ • x)) '' Metric.ball 0 r =
      spineBaseChart n '' Metric.ball p (ρ * r) := by
  have hDist (x : SpineBase n) : dist (p + ρ • x) p = ρ * dist x 0 := by
    simpa only [smul_zero, add_zero] using dist_spineBase_affine p x 0 hρ.le
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨p + ρ • x, Metric.mem_ball.mpr ?_, rfl⟩
    rw [hDist]
    exact mul_lt_mul_of_pos_left (Metric.mem_ball.mp hx) hρ
  · rintro ⟨w, hw, rfl⟩
    let x := ρ⁻¹ • (w - p)
    have hx : p + ρ • x = w := by
      rw [show x = ρ⁻¹ • (w - p) from rfl, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul,
        add_comm p, sub_add_cancel]
    refine ⟨x, Metric.mem_ball.mpr ?_, congrArg (spineBaseChart n) hx⟩
    apply lt_of_mul_lt_mul_left _ hρ.le
    rw [← hDist x, hx]
    exact Metric.mem_ball.mp hw

/-- A physical scaled bound controls the source in normalized Hilbert
coordinates. The factor `2^α` compares the joint and Hilbert distances. -/
theorem holderBoundOn_spineBase_of_cylScaledHolderOn_le
    (α B : ℝ≥0) (p : SpineBase n) {ρ : ℝ} (hρ : 0 < ρ)
    (D : Set (SpineBase n)) (u : Point n → E) :
    let T := fun x => spineBaseChart n (p + ρ • x)
    cylScaledHolderOn α ρ (T '' D) u ≤ (B : ℝ≥0∞) →
    HolderBoundOn α D (u ∘ T) ((2 : ℝ≥0) ^ (α : ℝ) * B) := by
  intro T h
  have hB : cylScaledHolderOn α ρ (T '' D) u ≤ ENNReal.ofReal (B : ℝ) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using h
  constructor
  · intro x hx
    have h₀ : ‖u (T x)‖ ≤ (B : ℝ) :=
      norm_le_of_cylScaledHolderOn_le B.coe_nonneg hB (mem_image_of_mem T hx)
    have h₂ : (1 : ℝ) ≤ 2 ^ (α : ℝ) := Real.one_le_rpow (by norm_num) α.coe_nonneg
    change ‖u (T x)‖ ≤ (((2 : ℝ≥0) ^ (α : ℝ) * B : ℝ≥0) : ℝ)
    rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat]
    exact h₀.trans (le_mul_of_one_le_left B.coe_nonneg h₂)
  · refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    have hInc := norm_sub_le_of_cylScaledHolderOn_le hρ B.coe_nonneg hB
      (mem_image_of_mem T hx) (mem_image_of_mem T hy)
    have hJoint : jointDist (T x) (T y) ≤ 2 * (ρ * dist x y) := by
      rw [← dist_spineBase_affine p x y hρ.le]
      exact jointDist_spineBase_le (p + ρ • x) (p + ρ • y)
    have hJ₀ : 0 ≤ jointDist (T x) (T y) := add_nonneg (abs_nonneg _) (norm_nonneg _)
    have hPow : jointDist (T x) (T y) ^ (α : ℝ) ≤
        (2 : ℝ) ^ (α : ℝ) * (ρ ^ (α : ℝ) * dist x y ^ (α : ℝ)) := by
      refine (Real.rpow_le_rpow hJ₀ hJoint α.coe_nonneg).trans_eq ?_
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hρ.le dist_nonneg),
        Real.mul_rpow hρ.le dist_nonneg]
    rw [dist_eq_norm]
    change ‖u (T x) - u (T y)‖ ≤ _
    rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat]
    refine hInc.trans ((mul_le_mul_of_nonneg_left hPow
      (div_nonneg B.coe_nonneg (Real.rpow_nonneg hρ.le _))).trans_eq ?_)
    field_simp [(Real.rpow_pos_of_pos hρ (α : ℝ)).ne']

/-- A normalized Hölder bound controls the physical scaled norm on the
image. Both the supremum and scaled seminorm are bounded by `B`. -/
theorem cylScaledHolderOn_spineBase_le_of_holderBoundOn
    (α B : ℝ≥0) (p : SpineBase n) {ρ : ℝ} (hρ : 0 < ρ)
    (D : Set (SpineBase n)) (u : Point n → E) :
    let T := fun x => spineBaseChart n (p + ρ • x)
    HolderBoundOn α D (u ∘ T) B →
    cylScaledHolderOn α ρ (T '' D) u ≤ (2 : ℝ≥0∞) * (B : ℝ≥0∞) := by
  intro T h
  have hρPow : 0 < ρ ^ (α : ℝ) := Real.rpow_pos_of_pos hρ _
  have hVal : ∀ z ∈ T '' D, ‖u z‖ ≤ (B : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    exact h.norm_le x hx
  have hInc : ∀ z ∈ T '' D, ∀ w ∈ T '' D,
      ‖u z - u w‖ ≤ ((B : ℝ) / ρ ^ (α : ℝ)) * jointDist z w ^ (α : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hDist : ρ * dist x y ≤ jointDist (T x) (T y) := by
      rw [← dist_spineBase_affine p x y hρ.le]
      exact spineBase_dist_le_jointDist (p + ρ • x) (p + ρ • y)
    calc
      _ ≤ (B : ℝ) * dist x y ^ (α : ℝ) := by
        have hxy := h.holder.dist_le hx hy
        rw [dist_eq_norm] at hxy
        exact hxy
      _ = ((B : ℝ) / ρ ^ (α : ℝ)) * (ρ * dist x y) ^ (α : ℝ) := by
        rw [Real.mul_rpow hρ.le dist_nonneg]
        field_simp [hρPow.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg hρ.le dist_nonneg) hDist α.coe_nonneg)
        (div_nonneg B.coe_nonneg hρPow.le)
  refine (cylScaledHolderOn_le_of_pointwise α hρ.le hVal hInc).trans_eq ?_
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hρPow.ne', ENNReal.ofReal_coe_nnreal, ← two_mul]

end Schauder.Analyticity
