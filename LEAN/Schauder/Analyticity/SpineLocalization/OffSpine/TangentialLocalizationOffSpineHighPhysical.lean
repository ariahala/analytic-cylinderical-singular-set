import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineGeometricAllHigh
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineNorms
import Schauder.Analyticity.SpineLocalization.NearSpine.TangentialLocalizationFixedEstimate

/-! Off-spine estimates for the physical higher Sobolev jets and scaled cylinder norms. -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff ENNReal NNReal

open private translationOp_eq_of_eqOn
  from Schauder.Estimates.FixedDomain.Minimal.Spectral.MinimalFixedCylinderProjection
open private high_section_smul from Schauder.Analyticity.SpineLocalization.NearSpine.TangentialLocalizationFixedEstimate

noncomputable section

private theorem offSpine_normalized_shifted_graph {l d n s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (k : ℕ) {D : Set (Point n)} (hD : IsOpen D)
    {z f : Point n → LinkSobolev A s}
    (hq : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • z p) D)
    (hR : ∀ p ∈ D, p.1 ≠ 0)
    {p : Point n} (hp : p ∈ D) {u : LinkSobolev A (s + 2)}
    (hu : agrees_at_lower_order A (show s ≤ s + 2 by omega) u (p.1⁻¹ • z p))
    (h : has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
      (p.1 • translationOp k z p - f p)) :
    has_shifted_jacobi_image A k s u
      (normalizedSuperlinearBase k (fun p => p.1⁻¹ • z p) p - f p) := by
  let q : Point n → LinkSobolev A s := fun p => p.1⁻¹ • z p
  have hz : EqOn z (fun p => p.1 • q p) D := by
    intro x hx
    change z x = x.1 • x.1⁻¹ • z x
    rw [smul_smul, mul_inv_cancel₀ (hR x hx), one_smul]
  have hr := radial_smul_translationOp_sub_eq_normalizedSuperlinearBase k (hR p hp)
    (hq.contDiffAt (hD.mem_nhds hp))
  have hJ := has_jacobi_value_sub_shift A ((k : ℝ) - 1)
    (show 2 ≤ s + 2 by omega) (show s ≤ s + 2 by omega) h
  rw [(agrees_at_lower_order_iff A _ _ _).1 hu,
    translationOp_eq_of_eqOn k hD hz hp, sub_right_comm, hr] at hJ
  exact hJ

set_option maxHeartbeats 450000 in
/-- The higher-order high-mode jets in the physical patch, with the
resolvent loss carried by the value bound of the normalized height. -/
theorem exists_offSpine_high_physical_jet_estimate
    (l m n s : ℕ) (hl : 1 ≤ l) (hs₂ : 2 ≤ s) (Γ : Set (Vec (l + 1 + m)))
    (φ : ContDiffBump (0 : SpineBase n)) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let k := l + 1
    ∃ C : ℝ≥0, ∀ (A : LinkAtlas l Γ), is_minimal_cone_link A →
      ∀ αsp : ℝ, is_spectral_exponent A k αsp → (α : ℝ) < αsp →
      ∀ (p : SpineBase n) {ρ S : ℝ}, 0 < ρ → ρ ≤ superlinearRadius (spineBaseRadial n) p →
      ∀ (z f : Point n → LinkSobolev A s) (M G : ℝ≥0),
        let O := spineBaseChart n '' ball p (ρ * (1 / 8))
        let D := spineBaseChart n '' ball p (ρ * (1 / 16))
        let q := fun y : Point n => y.1⁻¹ • z y
        let ratio : ℝ≥0 := (ρ / superlinearRadius (spineBaseRadial n) p).toNNReal
        O ⊆ cylinder n S →
        (∀ y ∈ cylinder n S, is_high_link_section A k (z y)) →
        ContDiffOn ℝ 2 q (cylinder n S) →
        (∀ y ∈ O, ‖q y‖ ≤ M) →
        cylScaledHolderOn α ρ O f ≤ (G : ℝ≥0∞) →
        (∀ y ∈ cylinder n S, ∃ u : LinkSobolev A (s + 2),
          agrees_at_lower_order A (show s ≤ s + 2 by omega) u (q y) ∧
          has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u (y.1 • translationOp k z y - f y)) →
        ∃ (Q : Point n → LinkSobolev A (s + 2))
          (F : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
          (∀ y ∈ D, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q y) (q y)) ∧
          (∀ y ∈ D, agrees_array_at_lower_order A (show s ≤ s + 1 by omega)
            (F y) (rCylGradient q y)) ∧
          cylScaledHolderOn α ρ D Q + cylScaledHolderOn α ρ D F +
            cylScaledHolderOn α ρ D (rSqCylHessian q) ≤
            (C : ℝ≥0∞) * ((G + (ratio ^ 2)⁻¹ * M : ℝ≥0) : ℝ≥0∞) := by
  intro k
  obtain ⟨C, hC⟩ :=
    exists_offSpine_geometric_high_jet_estimate l m n s hl hs₂ Γ φ hα₀ hα₁
  let N : ℝ≥0 := ↑(n + 1 : ℕ)
  refine ⟨4 * (1 + N + N * N) * C, ?_⟩
  intro A hA αsp hsp hαsp p ρ S hρ hρp z f M G O D q ratio hSub hHigh hq hM hf hGraph
  let chart := spineBaseChart n
  let X := fun x : SpineBase n => chart (p + ρ • x)
  let W := ball (0 : SpineBase n) (1 / 16)
  let V := ball (0 : SpineBase n) (1 / 8)
  have hD : X '' W = D := spineBase_affine_image_ball p hρ (1 / 16)
  have hO : X '' V = O := spineBase_affine_image_ball p hρ (1 / 8)
  have hOpen : IsOpen (cylinder n S) := isOpen_Ioo.prod isOpen_ball
  have hSource : HolderBoundOn α V (f ∘ X) ((2 : ℝ≥0) ^ (α : ℝ) * G) := by
    apply holderBoundOn_spineBase_of_cylScaledHolderOn_le α G p hρ V f
    change cylScaledHolderOn α ρ (X '' V) f ≤ (G : ℝ≥0∞)
    rwa [hO]
  have hShift (y : Point n) (hy : y ∈ O) : ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) u (q y) ∧
      has_shifted_jacobi_image A k s u (normalizedSuperlinearBase k q y - f y) := by
    obtain ⟨u, hu, hJ⟩ := hGraph y (hSub hy)
    exact ⟨u, hu, offSpine_normalized_shifted_graph A k hOpen hq
      (fun p hp => (show 0 < p.1 from hp.1.1).ne') (hSub hy) hu hJ⟩
  obtain ⟨Q', F', hQ', hF', hQB, hFB, hHB⟩ := hC A hA αsp hsp hαsp p hρ hρp
    (q := q) (f := f) (M := M) (G := (2 : ℝ≥0) ^ (α : ℝ) * G)
    (fun y hy => high_section_smul A k (hHigh y (hSub hy)) y.1⁻¹)
    (hq.mono hSub) hM hSource hShift
  let Y (y : Point n) := ρ⁻¹ • (chart.symm y - p)
  have hInv (x : SpineBase n) : Y (X x) = x := by
    change ρ⁻¹ • (chart.symm (chart (p + ρ • x)) - p) = x
    rw [chart.symm_apply_apply, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hρ.ne', one_smul]
  let Q := Q' ∘ Y
  let F := F' ∘ Y
  let K := 2 * C * (G + (ratio ^ 2)⁻¹ * M)
  have h₂ : (2 : ℝ≥0) ^ (α : ℝ) ≤ 2 := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_rpow, NNReal.coe_ofNat]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hα₁.le)).trans_eq
      (Real.rpow_one 2)
  have hK : C * ((2 : ℝ≥0) ^ (α : ℝ) * G + (ratio ^ 2)⁻¹ * M) ≤ K := by
    calc
      _ ≤ C * (2 * G + (ratio ^ 2)⁻¹ * M) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h₂ zero_le) le_rfl) zero_le
      _ ≤ C * (2 * G + 2 * ((ratio ^ 2)⁻¹ * M)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (le_mul_of_one_le_left zero_le (by norm_num))) zero_le
      _ = K := by dsimp only [K]; ring
  have hQ : HolderBoundOn α W (Q ∘ X) K :=
    (hQB.mono hK).congr (fun x _ => (congrArg Q' (hInv x)).symm)
  have hF : HolderBoundOn α W (F ∘ X) (N * K) :=
    (hFB.mono (mul_le_mul_of_nonneg_left hK zero_le)).congr (fun x _ => (congrArg F' (hInv x)).symm)
  have hH : HolderBoundOn α W (rSqCylHessian q ∘ X) (N * (N * K)) :=
    hHB.mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK zero_le) zero_le)
  refine ⟨Q, F, ?_, ?_, ?_⟩
  · rw [← hD]
    rintro _ ⟨x, hx, rfl⟩
    change agrees_at_lower_order A _ (Q' (Y (X x))) _
    rw [hInv]
    exact hQ' x hx
  · rw [← hD]
    rintro _ ⟨x, hx, rfl⟩
    change agrees_array_at_lower_order A _ (F' (Y (X x))) _
    rw [hInv]
    exact hF' x hx
  · rw [← hD]
    have hQphys := cylScaledHolderOn_spineBase_le_of_holderBoundOn α K p hρ W Q hQ
    have hFphys := cylScaledHolderOn_spineBase_le_of_holderBoundOn α (N * K) p hρ W F hF
    have hHphys := cylScaledHolderOn_spineBase_le_of_holderBoundOn α (N * (N * K))
      p hρ W (rSqCylHessian q) hH
    refine (add_le_add (add_le_add hQphys hFphys) hHphys).trans_eq ?_
    have htwo : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := by norm_num
    simp only [htwo, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    congr 1
    dsimp only [K]
    ring

end

end Schauder.Analyticity
