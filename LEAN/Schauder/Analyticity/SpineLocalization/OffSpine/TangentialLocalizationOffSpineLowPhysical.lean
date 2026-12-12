import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineLowEstimates
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineNorms

/-!
# Scaled physical estimates for the two low-mode jet families
-/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff ENNReal NNReal

private theorem offSpine_low_physical_component_bound
    {C N c d : ℝ≥0} (G L M : ℝ≥0) (hd : d ≤ N) (hc : c ≤ C) :
    ((2 : ℝ≥0∞) * ((d * (c * (2 * G + L * M)) : ℝ≥0) : ℝ≥0∞)) ≤
      ((4 * C * N * (G + L * M) : ℝ≥0) : ℝ≥0∞) := by
  have hSourceBound : 2 * G + L * M ≤ 2 * (G + L * M) := by
    rw [mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h : 2 * (d * (c * (2 * G + L * M))) ≤ 4 * C * N * (G + L * M) := by
    calc
      _ ≤ 2 * (N * (C * (2 * (G + L * M)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul' hd (mul_le_mul' hc hSourceBound)) zero_le
      _ = _ := by ring
  simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using ENNReal.coe_le_coe.mpr h

private theorem offSpine_low_source_bound {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {α G : ℝ≥0} (hα₁ : α ≤ 1) (p : SpineBase n) {ρ : ℝ} (hρ : 0 < ρ) (f : Point n → E)
    (hf : cylScaledHolderOn α ρ (spineBaseChart n '' ball p (ρ * (1 / 8))) f ≤ (G : ℝ≥0∞)) :
    HolderBoundOn α (ball (0 : SpineBase n) (1 / 8))
      (fun x => f (spineBaseChart n (p + ρ • x))) (2 * G) := by
  let T (x : SpineBase n) := spineBaseChart n (p + ρ • x)
  have hImage : T '' ball 0 (1 / 8) = spineBaseChart n '' ball p (ρ * (1 / 8)) :=
    spineBase_affine_image_ball p hρ (1 / 8)
  have hPow : (2 : ℝ≥0) ^ (α : ℝ) ≤ 2 := by
    exact_mod_cast (show (2 : ℝ) ^ (α : ℝ) ≤ 2 by
      calc
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hα₁)
        _ = _ := Real.rpow_one 2)
  have h := holderBoundOn_spineBase_of_cylScaledHolderOn_le α G p hρ (ball 0 (1 / 8)) f
    (by change cylScaledHolderOn α ρ (T '' ball 0 (1 / 8)) f ≤ _; rwa [hImage])
  exact h.mono (mul_le_mul_of_nonneg_right hPow (show 0 ≤ G from zero_le))

private theorem offSpine_low_output_bound {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {α J : ℝ≥0} (p : SpineBase n) {ρ : ℝ} (hρ : 0 < ρ) (u : Point n → E)
    (hu : HolderBoundOn α (ball (0 : SpineBase n) (1 / 16))
      (fun x => u (spineBaseChart n (p + ρ • x))) J) :
    cylScaledHolderOn α ρ (spineBaseChart n '' ball p (ρ * (1 / 16))) u ≤
      (2 : ℝ≥0∞) * (J : ℝ≥0∞) := by
  rw [← spineBase_affine_image_ball p hρ (1 / 16)]
  exact cylScaledHolderOn_spineBase_le_of_holderBoundOn α J p hρ (ball 0 (1 / 16)) u hu

set_option maxHeartbeats 900000 in
private theorem exists_translation_offSpine_physical_jet_estimate
    (n k : ℕ) (hk : 2 ≤ k) (φ : ContDiffBump (0 : SpineBase n))
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (N : ℝ≥0), (Module.finrank ℝ E : ℝ≥0) ≤ N →
      ∀ (p : SpineBase n) {ρ : ℝ}, 0 < ρ → ρ ≤ superlinearRadius (spineBaseRadial n) p →
      ∀ {z f : Point n → E} (M G : ℝ≥0),
        let O := spineBaseChart n '' ball p (ρ * (1 / 8))
        let D := spineBaseChart n '' ball p (ρ * (1 / 16))
        let L := (superlinearRadius (spineBaseRadial n) p / ρ ^ 2).toNNReal
        ContDiffOn ℝ 2 z O →
        (∀ y ∈ O, ‖z y‖ ≤ (M : ℝ)) →
        cylScaledHolderOn α ρ O f ≤ (G : ℝ≥0∞) →
        (∀ y ∈ O, translationOp k z y = y.1⁻¹ • f y) →
        cylScaledHolderOn α ρ D (cylGradient z) + cylScaledHolderOn α ρ D (weightedHessian z) ≤
          ((C * N * (G + L * M) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := exists_translation_offSpine_cylinder_jet_estimate n k hk φ hα hα₁
  refine ⟨8 * C, ?_⟩
  intro E _ _ _ N hN p ρ hρ hρp z f M G O D L hz hM hf hEq
  have hf' := offSpine_low_source_bound hα₁.le p hρ f hf
  obtain ⟨hg, hh⟩ := hC p hρ hρp hz hM hf' hEq
  let B := 4 * C * N * (G + L * M)
  have hB := offSpine_low_physical_component_bound G L M hN (le_refl C)
  have hGrad : cylScaledHolderOn α ρ D (cylGradient z) ≤ (B : ℝ≥0∞) :=
    (offSpine_low_output_bound p hρ (cylGradient z) hg).trans hB
  have hHess : cylScaledHolderOn α ρ D (weightedHessian z) ≤ (B : ℝ≥0∞) :=
    (offSpine_low_output_bound p hρ (weightedHessian z) hh).trans hB
  refine (add_le_add hGrad hHess).trans_eq ?_
  rw [← ENNReal.coe_add]
  exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (by dsimp only [B]; ring)

set_option maxHeartbeats 900000 in
private theorem exists_degreeOne_offSpine_physical_jet_estimate
    (n k : ℕ) (φ : ContDiffBump (0 : SpineBase n))
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (N : ℝ≥0), (Module.finrank ℝ E : ℝ≥0) ≤ N →
      ∀ (p : SpineBase n) {ρ : ℝ}, 0 < ρ → ρ ≤ superlinearRadius (spineBaseRadial n) p →
      ∀ {z f : Point n → E} (M G : ℝ≥0),
        let O := spineBaseChart n '' ball p (ρ * (1 / 8))
        let D := spineBaseChart n '' ball p (ρ * (1 / 16))
        let L := ((ρ / superlinearRadius (spineBaseRadial n) p).toNNReal ^ 2)⁻¹
        ContDiffOn ℝ 2 z O →
        (∀ y ∈ O, ‖z y‖ ≤ (M : ℝ)) →
        cylScaledHolderOn α ρ O f ≤ (G : ℝ≥0∞) →
        (∀ y ∈ O, degreeOneOp k z y = (y.1 ^ 2)⁻¹ • f y) →
        cylScaledHolderOn α ρ D z + cylScaledHolderOn α ρ D (rCylGradient z) +
          cylScaledHolderOn α ρ D (rSqCylHessian z) ≤
          ((C * N * (G + L * M) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := exists_degreeOne_offSpine_cylinder_jet_estimate n k φ hα hα₁
  refine ⟨12 * C, ?_⟩
  intro E _ _ _ N hN p ρ hρ hρp z f M G O D L hz hM hf hEq
  have hf' := offSpine_low_source_bound hα₁.le p hρ f hf
  obtain ⟨hv, hg, hh⟩ := hC p hρ hρp hz hM hf' hEq
  let B := 4 * C * N * (G + L * M)
  have hB := offSpine_low_physical_component_bound G L M hN (le_refl C)
  have hVal : cylScaledHolderOn α ρ D z ≤ (B : ℝ≥0∞) :=
    (offSpine_low_output_bound p hρ z hv).trans hB
  have hGrad : cylScaledHolderOn α ρ D (rCylGradient z) ≤ (B : ℝ≥0∞) :=
    (offSpine_low_output_bound p hρ (rCylGradient z) hg).trans hB
  have hHess : cylScaledHolderOn α ρ D (rSqCylHessian z) ≤ (B : ℝ≥0∞) :=
    (offSpine_low_output_bound p hρ (rSqCylHessian z) hh).trans hB
  refine (add_le_add (add_le_add hVal hGrad) hHess).trans_eq ?_
  simp only [← ENNReal.coe_add]
  exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (by dsimp only [B]; ring)

/-- Convert the low-mode interior estimates in normalized coordinates to
the scaled physical cylinder norms used by the covering. -/
theorem exists_offSpine_low_physical_jet_estimate
    (n k : ℕ) (hk : 2 ≤ k) (φ : ContDiffBump (0 : SpineBase n))
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ {E₀ E₁ : Type*}
      [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
      [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
      (N : ℝ≥0), (Module.finrank ℝ E₀ : ℝ≥0) ≤ N → (Module.finrank ℝ E₁ : ℝ≥0) ≤ N →
      ∀ (p : SpineBase n) {ρ : ℝ}, 0 < ρ → ρ ≤ superlinearRadius (spineBaseRadial n) p →
      ∀ {z₀ f₀ : Point n → E₀} {z₁ f₁ : Point n → E₁} (M₀ M₁ G : ℝ≥0),
        let O := spineBaseChart n '' ball p (ρ * (1 / 8))
        let D := spineBaseChart n '' ball p (ρ * (1 / 16))
        let r := superlinearRadius (spineBaseRadial n) p
        let L₀ := (r / ρ ^ 2).toNNReal
        let L₁ := ((ρ / r).toNNReal ^ 2)⁻¹
        ContDiffOn ℝ 2 z₀ O → ContDiffOn ℝ 2 z₁ O →
        (∀ y ∈ O, ‖z₀ y‖ ≤ (M₀ : ℝ)) → (∀ y ∈ O, ‖z₁ y‖ ≤ (M₁ : ℝ)) →
        cylScaledHolderOn α ρ O f₀ ≤ (G : ℝ≥0∞) →
        cylScaledHolderOn α ρ O f₁ ≤ (G : ℝ≥0∞) →
        (∀ y ∈ O, translationOp k z₀ y = y.1⁻¹ • f₀ y) →
        (∀ y ∈ O, degreeOneOp k z₁ y = (y.1 ^ 2)⁻¹ • f₁ y) →
        (cylScaledHolderOn α ρ D (cylGradient z₀) +
            cylScaledHolderOn α ρ D (weightedHessian z₀) ≤
          ((C * N * (G + L₀ * M₀) : ℝ≥0) : ℝ≥0∞)) ∧
        (cylScaledHolderOn α ρ D z₁ + cylScaledHolderOn α ρ D (rCylGradient z₁) +
            cylScaledHolderOn α ρ D (rSqCylHessian z₁) ≤
          ((C * N * (G + L₁ * M₁) : ℝ≥0) : ℝ≥0∞)) := by
  obtain ⟨C₀, hC₀⟩ := exists_translation_offSpine_physical_jet_estimate n k hk φ hα hα₁
  obtain ⟨C₁, hC₁⟩ := exists_degreeOne_offSpine_physical_jet_estimate n k φ hα hα₁
  refine ⟨C₀ + C₁, ?_⟩
  intro E₀ E₁ _ _ _ _ _ _ N hN₀ hN₁ p ρ hρ hρp z₀ f₀ z₁ f₁ M₀ M₁ G O D r L₀ L₁
    hz₀ hz₁ hM₀ hM₁ hf₀ hf₁ hEq₀ hEq₁
  constructor
  · refine (hC₀ N hN₀ p hρ hρp M₀ G hz₀ hM₀ hf₀ hEq₀).trans (ENNReal.coe_le_coe.mpr ?_)
    exact mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl
  · refine (hC₁ N hN₁ p hρ hρp M₁ G hz₁ hM₁ hf₁ hEq₁).trans (ENNReal.coe_le_coe.mpr ?_)
    exact mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl

end Schauder.Analyticity
