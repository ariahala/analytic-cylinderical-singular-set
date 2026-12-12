import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationRemainderSystem
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationDegreeOneRank
import Schauder.Analyticity.SpineLocalization.NearSpine.TangentialLocalizationNearSpineHigh
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineHighPhysical
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineLowPhysical
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPatchHigh
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationScaleBudget

/-!
# Local and global jet bounds for the localization remainder
-/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff ENNReal NNReal

private theorem anchor_div_le {r r₀ B : ℝ} (hr₀ : 0 < r₀) (h : r₀ / 2 ≤ r)
    (hB : 0 ≤ B) : B / r ≤ 2 * B / r₀ := by
  have hr : 0 < r := (half_pos hr₀).trans_le h
  calc
    _ ≤ B / (r₀ / 2) := div_le_div_of_nonneg_left hB (half_pos hr₀) h
    _ = _ := by field_simp [hr₀.ne']

private theorem anchor_div_sq_le {r r₀ B : ℝ} (hr₀ : 0 < r₀) (h : r₀ / 2 ≤ r)
    (hB : 0 ≤ B) : B / r ^ 2 ≤ 4 * B / r₀ ^ 2 := by
  calc
    _ ≤ B / (r₀ / 2) ^ 2 := div_le_div_of_nonneg_left hB (pow_pos (half_pos hr₀) 2)
      (pow_le_pow_left₀ (half_pos hr₀).le h 2)
    _ = _ := by field_simp [hr₀.ne']; ring

set_option maxHeartbeats 1500000 in
/-- Combine the local estimates from the coarse and even-kernel anchors.
The source and value bounds are the quantities supplied by the
localization remainder calculations. -/
theorem exists_localization_remainder_jet_bound
    (l m n s : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hs : (l : ℝ) / 2 + 2 < (s : ℝ))
    (Γ : Set (Vec (l + 1 + m))) (σ : ℝ) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    let k := l + 1
    ∃ C : ℝ≥0, ∀ (A : LinkAtlas l Γ), is_minimal_cone_link A →
      ∀ αsp : ℝ, is_spectral_exponent A k αsp → (α : ℝ) < min σ αsp →
      ∀ {R S : ℝ}, R < S → S - R ≤ 1 →
      ∀ (zH fH : Point n → LinkSobolev A s) (z₀ f₀ : Point n → Vec (k + m))
        (z₁ f₁ : Point n → ↥(linkDegreeOneSubspace A k)) (F M : ℝ≥0),
        let δ := (S - R).toNNReal
        let T := R + (δ : ℝ) / 2
        let q := fun p : Point n => p.1⁻¹ • zH p
        let G := F * δ ^ (α : ℝ)
        let Mnear := M * δ ^ (α : ℝ)
        let Mfar := M * δ ^ (1 + (α : ℝ))
        MinimalLinearSystemOn A k T zH fH z₀ f₀ z₁ f₁ →
        (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ δ → ∀ D ⊆ cylinder n T,
          cylScaledHolderOn α ρ D fH ≤ (G : ℝ≥0∞) ∧
          cylScaledHolderOn α ρ D f₀ ≤ (G : ℝ≥0∞) ∧
          cylScaledHolderOn α ρ D f₁ ≤ (G : ℝ≥0∞)) →
        (∀ p ∈ cylinder n T,
          ‖zH p‖ ≤ (Mnear : ℝ) ∧ ‖z₀ p‖ ≤ (Mnear : ℝ) ∧ ‖p.1 • z₁ p‖ ≤ (Mnear : ℝ)) →
        (∀ p ∈ cylinder n T,
          ‖q p‖ ≤ (Mfar : ℝ) / p.1 ^ 2 ∧ ‖z₀ p‖ ≤ (Mfar : ℝ) / p.1 ∧
          ‖z₁ p‖ ≤ (Mfar : ℝ) / p.1 ^ 2) →
        ∃ (Q : Point n → LinkSobolev A (s + 2))
          (W : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
          (∀ p ∈ cylinder n R, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p)) ∧
          (∀ p ∈ cylinder n R, agrees_array_at_lower_order A (show s ≤ s + 1 by omega)
            (W p) (rCylGradient q p)) ∧
          cylHolder α R Q + cylHolder α R W + cylHolder α R (rSqCylHessian q) +
            cylHolder α R (cylGradient z₀) + cylHolder α R (weightedHessian z₀) +
            cylHolder α R z₁ + cylHolder α R (rCylGradient z₁) + cylHolder α R (rSqCylHessian z₁) ≤
            ((C * (F + δ⁻¹ * M) : ℝ≥0) : ℝ≥0∞) := by
  intro k
  classical
  by_cases hModel : ∃ A₀ : LinkAtlas l Γ, is_minimal_cone_link A₀
  · obtain ⟨A₀, hA₀⟩ := hModel
    have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp (hA₀.1.2.1 θ.property)
    let dim : ℝ≥0 := (k + m : ℕ) + Module.finrank ℝ (linkDegreeOneSubspace A₀ k)
    let φ : ContDiffBump (0 : SpineBase n) := ⟨1, 2, by norm_num, by norm_num⟩
    have hk : 2 ≤ k := by dsimp [k]; omega
    have hs₂ : 2 ≤ s := by
      by_contra! h
      have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast (show s ≤ 1 by omega)
      linarith only [hs, hs', Nat.cast_nonneg (α := ℝ) l]
    have hs' : ((k : ℝ) - 1) / 2 + 2 < (s : ℝ) := by
      simpa only [k, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hs
    obtain ⟨CL, hCL⟩ := proposition_2_10_spineRescale k m hk hm Γ n hn σ hσ₀ hσ₁ s hs' α hα
    obtain ⟨CH, hCH⟩ := exists_nearSpine_high_jet_estimate l m n s hl hm hn hs Γ α hα hα₁
    obtain ⟨FL, hFL⟩ := exists_offSpine_low_physical_jet_estimate n k hk φ hα hα₁
    obtain ⟨FH, hFH⟩ := exists_offSpine_high_physical_jet_estimate l m n s hl hs₂ Γ φ hα hα₁
    let C₀ := 6 * CL + 2 * CH + 2048 * (FL * dim) + 1024 * FH
    refine ⟨12288 * C₀, ?_⟩
    intro A hA αsp hsp hαsp R S hRS hδ₁ zH fH z₀ f₀ z₁ f₁ F M δ T q G Mnear Mfar
      hSys hSource hNear hFar
    have hδα : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
    have hδαsp : (α : ℝ) < αsp := (lt_min_iff.mp hαsp).2
    have hδr : (δ : ℝ) = S - R := Real.coe_toNNReal _ (sub_nonneg.mpr hRS.le)
    have hδ : 0 < δ := by exact_mod_cast (show (0 : ℝ) < δ by rw [hδr]; exact sub_pos.mpr hRS)
    let B := localizationPatchBudget α δ F M
    let J := C₀ * (F + δ⁻¹ * M)
    have hJ : ENNReal.ofReal ((J : ℝ) * (S - R) ^ (α : ℝ)) = ((C₀ * B : ℝ≥0) : ℝ≥0∞) := by
      rw [← hδr]
      have h : (J : ℝ) * (δ : ℝ) ^ (α : ℝ) = ((C₀ * B : ℝ≥0) : ℝ) := by
        simp only [B, J, localizationPatchBudget, NNReal.coe_mul, NNReal.coe_rpow]
        ring
      rw [h, ENNReal.ofReal_coe_nnreal]
    have hNr : (Module.finrank ℝ (Vec (k + m)) : ℝ≥0) ≤ dim := by
      dsimp [dim]
      rw [finrank_euclideanSpace_fin]
      exact le_self_add
    have hN₁ : (Module.finrank ℝ (linkDegreeOneSubspace A k) : ℝ≥0) ≤ dim :=
      (show (Module.finrank ℝ (linkDegreeOneSubspace A k) : ℝ≥0) ≤
          (Module.finrank ℝ (linkDegreeOneSubspace A₀ k) : ℝ≥0) by
        exact_mod_cast finrank_linkDegreeOneSubspace_le_of_atlas A A₀ hsphere k).trans le_add_self
    letI : FiniteDimensional ℝ (linkDegreeOneSubspace A k) :=
      finiteDimensional_linkDegreeOneSubspace A hsphere k
    have hNearBound (p : Point n) (hp : p ∈ cylinder n R) :
        let ρ := (δ : ℝ) / 2
        let D := spineRescale p.2 ρ '' cylinder n (1 / 2)
        (∃ (Q : Point n → LinkSobolev A (s + 2))
          (W : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
          (∀ y ∈ D, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q y) (q y)) ∧
          (∀ y ∈ D, agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (W y) (rCylGradient q y)) ∧
          cylScaledHolderOn α ρ D Q + cylScaledHolderOn α ρ D W +
            cylScaledHolderOn α ρ D (rSqCylHessian q) ≤ ((C₀ * B : ℝ≥0) : ℝ≥0∞)) ∧
        cylScaledHolderOn α ρ D (cylGradient z₀) + cylScaledHolderOn α ρ D (weightedHessian z₀) +
          cylScaledHolderOn α ρ D z₁ + cylScaledHolderOn α ρ D (rCylGradient z₁) +
            cylScaledHolderOn α ρ D (rSqCylHessian z₁) ≤ ((C₀ * B : ℝ≥0) : ℝ≥0∞) := by
      intro ρ D
      let O := spineRescale p.2 ρ '' cylinder n 1
      have hρ : 0 < ρ := by dsimp [ρ]; positivity
      have hpNorm : ‖p.2‖ < R := by simpa only [mem_ball, dist_zero_right] using hp.2
      have hfit : ‖p.2‖ + ρ ≤ T := by dsimp [T, ρ]; linarith
      have hO : O ⊆ cylinder n T := by
        rintro _ ⟨x, hx, rfl⟩
        exact mapsTo_spineRescale_cylinder p.2 hρ (by simpa only [mul_one] using hfit) hx
      obtain ⟨hfH, hf₀, hf₁⟩ := hSource ρ hρ.le (by dsimp [ρ]; linarith only [δ.coe_nonneg]) O hO
      have hY := add_le_add (add_le_add hfH hf₀) hf₁
      have hA_H := norm_le_cylSupOn_of_bound (fun y hy => (hNear y (hO hy)).1)
      have hA₀ := norm_le_cylSupOn_of_bound (fun y hy => (hNear y (hO hy)).2.1)
      have hA₁ := norm_le_cylSupOn_of_bound (fun y hy => (hNear y (hO hy)).2.2)
      have hρInv : ENNReal.ofReal (ρ⁻¹) = (((δ / 2)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        simp only [NNReal.coe_inv, NNReal.coe_div, NNReal.coe_ofNat, ρ]
      have hBoundH : cylScaledHolderOn α ρ O fH + ENNReal.ofReal (ρ⁻¹) * cylSupOn O zH ≤
          ((2 * B : ℝ≥0) : ℝ≥0∞) := by
        rw [hρInv]
        refine (add_le_add hfH (mul_le_mul_right hA_H _)).trans ?_
        simp only [← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe]
        exact localization_near_anchor_budget α hδ F M
      obtain ⟨Q, W, hQ, hW, hH⟩ := hCH A hA αsp hsp
        (lt_min ((lt_min_iff.mp hαsp).1.trans hσ₁) hδαsp) p.2 hρ hfit zH fH
        (fun y hy => (hSys.high y hy).1) hSys.highSmooth hSys.highBound
        (hfH.trans_lt ENNReal.coe_lt_top) hSys.highEquation
      refine ⟨⟨Q, W, hQ, hW, hH.trans ((mul_le_mul_right hBoundH _).trans ?_)⟩, ?_⟩
      · rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
        calc
          CH * (2 * B) = (2 * CH) * B := by ring
          _ ≤ C₀ * B := mul_le_mul_left (le_add_self.trans (le_self_add.trans le_self_add)) _
      · have hYfinite := hY.trans_lt (ENNReal.add_lt_top.mpr
          ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩, ENNReal.coe_lt_top⟩)
        obtain ⟨_, _, _, _, hL⟩ := hCL A hA αsp hsp hαsp p.2 hρ hfit zH z₀ z₁ fH f₀ f₁
          hSys.high hSys.highSmooth hSys.highBound hSys.translationSmooth hSys.translationBound
          hSys.degreeOneSmooth hSys.degreeOneBound hSys.highEquation hSys.translationEquation
          hSys.degreeOneEquation hSys.translationWeak hSys.degreeOneWeak hYfinite
        have hBudget : cylScaledHolderOn α ρ O fH + cylScaledHolderOn α ρ O f₀ +
            cylScaledHolderOn α ρ O f₁ + ENNReal.ofReal (ρ⁻¹) *
              (cylSupOn O zH + cylSupOn O z₀ + cylSupOn O (fun y => y.1 • z₁ y)) ≤
                ((6 * B : ℝ≥0) : ℝ≥0∞) := by
          rw [hρInv]
          refine (add_le_add hY (mul_le_mul_right (add_le_add (add_le_add hA_H hA₀) hA₁) _)).trans ?_
          simp only [← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe]
          calc
            _ = 3 * (F * δ ^ (α : ℝ) + (δ / 2)⁻¹ * (M * δ ^ (α : ℝ))) := by
              dsimp only [G, Mnear]
              ring
            _ ≤ 3 * (2 * B) := mul_le_mul_right (localization_near_anchor_budget α hδ F M) _
            _ = _ := by ring
        have hLow : cylScaledHolderOn α ρ D (cylGradient z₀) +
              cylScaledHolderOn α ρ D (weightedHessian z₀) + cylScaledHolderOn α ρ D z₁ +
              cylScaledHolderOn α ρ D (rCylGradient z₁) + cylScaledHolderOn α ρ D (rSqCylHessian z₁) ≤ _ :=
          (add_le_add (add_le_add (add_le_add (add_le_add le_add_self le_rfl) le_rfl) le_rfl) le_rfl).trans hL
        refine hLow.trans ((mul_le_mul_right hBudget _).trans ?_)
        rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
        calc
          CL * (6 * B) = (6 * CL) * B := by ring
          _ ≤ C₀ * B := mul_le_mul_left (le_self_add.trans (le_self_add.trans le_self_add)) _
    have hFarBound (p : Point n) (hp : p ∈ cylinder n R) (hFarP : (δ : ℝ) / 8 ≤ p.1) :
        let ρ := (δ : ℝ) / 16
        let c := (spineBaseChart n).symm p
        let D := spineBaseChart n '' ball c (ρ * (1 / 16))
        (∃ (Q : Point n → LinkSobolev A (s + 2))
          (W : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
          (∀ y ∈ D, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q y) (q y)) ∧
          (∀ y ∈ D, agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (W y) (rCylGradient q y)) ∧
          cylScaledHolderOn α ρ D Q + cylScaledHolderOn α ρ D W +
            cylScaledHolderOn α ρ D (rSqCylHessian q) ≤ ((C₀ * B : ℝ≥0) : ℝ≥0∞)) ∧
        cylScaledHolderOn α ρ D (cylGradient z₀) + cylScaledHolderOn α ρ D (weightedHessian z₀) +
          cylScaledHolderOn α ρ D z₁ + cylScaledHolderOn α ρ D (rCylGradient z₁) +
            cylScaledHolderOn α ρ D (rSqCylHessian z₁) ≤ ((C₀ * B : ℝ≥0) : ℝ≥0∞) := by
      intro ρ c D
      let O := spineBaseChart n '' ball c (ρ * (1 / 8))
      have hρ : 0 < ρ := by dsimp [ρ]; positivity
      have hRad : superlinearRadius (spineBaseRadial n) c = p.1 := by
        rw [superlinearRadius_spineBase, show spineBaseChart n c = p from
          (spineBaseChart n).apply_symm_apply p]
      have hClose : jointDist p p ≤ (S - R) / 512 := by
        simp only [jointDist, sub_self, abs_zero, norm_zero, zero_add]
        exact div_nonneg (sub_nonneg.mpr hRS.le) (by norm_num)
      have hFarR : (S - R) / 8 ≤ p.1 := by simpa only [hδr] using hFarP
      rcases tangentialLocalization_close_pair_cover hRS hp hp hClose with hN | hF
      · exact (not_lt_of_ge hFarR hN.1).elim
      obtain ⟨_, hρp', _, _, hMap, hComp⟩ := hF
      have hρp : ρ ≤ superlinearRadius (spineBaseRadial n) c := by rw [hRad]; simpa only [ρ, hδr] using hρp'
      have hO : O ⊆ cylinder n T := by
        rintro _ ⟨x, hx, rfl⟩
        simpa only [T, hδr] using hMap (by simpa only [ρ, hδr, c] using hx)
      have hRadComp (y : Point n) (hy : y ∈ O) : p.1 / 2 ≤ y.1 := by
        obtain ⟨x, hx, rfl⟩ := hy
        exact (hComp x (by simpa only [ρ, hδr, c] using hx)).1
      let r : ℝ≥0 := p.1.toNNReal
      have hr : (r : ℝ) = p.1 := Real.coe_toNNReal _ hp.1.1.le
      have hrPos : 0 < r := by exact_mod_cast (show (0 : ℝ) < r by rw [hr]; exact hp.1.1)
      let M₀ := 2 * Mfar / r
      let M₁ := 4 * Mfar / r ^ 2
      have hMA (y : Point n) (hy : y ∈ O) :
          ‖q y‖ ≤ (M₁ : ℝ) ∧ ‖z₀ y‖ ≤ (M₀ : ℝ) ∧ ‖z₁ y‖ ≤ (M₁ : ℝ) := by
        obtain ⟨hH, h₀, h₁⟩ := hFar y (hO hy)
        simp only [M₀, M₁, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, hr]
        exact ⟨hH.trans (anchor_div_sq_le hp.1.1 (hRadComp y hy) Mfar.coe_nonneg),
          h₀.trans (anchor_div_le hp.1.1 (hRadComp y hy) Mfar.coe_nonneg),
          h₁.trans (anchor_div_sq_le hp.1.1 (hRadComp y hy) Mfar.coe_nonneg)⟩
      obtain ⟨hfH, hf₀, hf₁⟩ := hSource ρ hρ.le
        (by dsimp [ρ]; linarith only [δ.coe_nonneg]) O hO
      have hrho : ρ = ((δ / 16 : ℝ≥0) : ℝ) := by simp only [ρ, NNReal.coe_div, NNReal.coe_ofNat]
      have hRatio : (ρ / superlinearRadius (spineBaseRadial n) c).toNNReal = δ / 16 / r := by
        rw [hRad, ← hr, hrho, ← NNReal.coe_div, Real.toNNReal_coe]
      have hLoss : (superlinearRadius (spineBaseRadial n) c / ρ ^ 2).toNNReal = r / (δ / 16) ^ 2 := by
        rw [hRad, ← hr, hrho, ← NNReal.coe_pow, ← NNReal.coe_div, Real.toNNReal_coe]
      have hBudget₀ : G + (r / (δ / 16) ^ 2) * M₀ ≤ 1024 * B := by
        dsimp only [M₀, Mfar]
        rw [show 2 * (M * δ ^ (1 + (α : ℝ))) = 2 * M * δ ^ (1 + (α : ℝ)) by ring,
          localization_translation_anchor_cancel α hδ hrPos M]
        change _ ≤ 1024 * localizationPatchBudget α δ F M
        unfold localizationPatchBudget
        dsimp only [G]
        rw [mul_add, mul_add, mul_comm F]
        exact add_le_add (le_mul_of_one_le_left (by positivity) (by norm_num))
          (mul_le_mul_left (by norm_num : (512 : ℝ≥0) ≤ 1024) _)
      have hBudget₁ : G + (((δ / 16 / r) ^ 2)⁻¹) * M₁ ≤ 1024 * B := by
        dsimp only [M₁, Mfar]
        rw [show 4 * (M * δ ^ (1 + (α : ℝ))) = 4 * M * δ ^ (1 + (α : ℝ)) by ring,
          localization_square_anchor_cancel α hδ hrPos M]
        change _ ≤ 1024 * localizationPatchBudget α δ F M
        unfold localizationPatchBudget
        dsimp only [G]
        rw [mul_add, mul_add, mul_comm F]
        exact add_le_add (le_mul_of_one_le_left (by positivity) (by norm_num)) le_rfl
      obtain ⟨Q, W, hQ, hW, hH⟩ := hFH A hA αsp hsp hδαsp c hρ hρp zH fH M₁ G
        hO (fun y hy => (hSys.high y hy).1) hSys.highSmooth (fun y hy => (hMA y hy).1)
        hfH hSys.highEquation
      obtain ⟨h₀, h₁⟩ := hFL dim hNr hN₁ c hρ hρp M₀ M₁ G
        (hSys.translationSmooth.mono hO) (hSys.degreeOneSmooth.mono hO)
        (fun y hy => (hMA y hy).2.1) (fun y hy => (hMA y hy).2.2)
        hf₀ hf₁ (fun y hy => hSys.translationEquation y (hO hy))
        (fun y hy => hSys.degreeOneEquation y (hO hy))
      refine ⟨⟨Q, W, hQ, hW, hH.trans ?_⟩, ?_⟩
      · rw [hRatio, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
        calc
          _ ≤ FH * (1024 * B) := mul_le_mul_right hBudget₁ _
          _ = 1024 * FH * B := by ring
          _ ≤ _ := mul_le_mul_left le_add_self _
      · have hb := add_le_add h₀ h₁
        rw [hLoss, hRatio] at hb
        refine (le_of_eq (by ac_rfl)).trans (hb.trans ?_)
        rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
        calc
          _ ≤ (FL * dim) * (1024 * B) + (FL * dim) * (1024 * B) :=
            add_le_add (mul_le_mul_right hBudget₀ _) (mul_le_mul_right hBudget₁ _)
          _ = 2048 * (FL * dim) * B := by ring
          _ ≤ _ := mul_le_mul_left (le_add_self.trans le_self_add) _
    have hLowNear (p : Point n) (hp : p ∈ cylinder n R) :
        let ρ := (S - R) / 2
        let D := spineRescale p.2 ρ '' cylinder n (1 / 2)
        cylScaledHolderOn α ρ D (cylGradient z₀) + cylScaledHolderOn α ρ D (weightedHessian z₀) +
          cylScaledHolderOn α ρ D z₁ + cylScaledHolderOn α ρ D (rCylGradient z₁) +
            cylScaledHolderOn α ρ D (rSqCylHessian z₁) ≤ ENNReal.ofReal ((J : ℝ) * (S - R) ^ (α : ℝ)) := by
      simpa only [hδr, hJ] using (hNearBound p hp).2
    have hLowFar (p : Point n) (hp : p ∈ cylinder n R) (hFp : (S - R) / 8 ≤ p.1) :
        let ρ := (S - R) / 16
        let D := spineBaseChart n '' ball ((spineBaseChart n).symm p) (ρ * (1 / 16))
        cylScaledHolderOn α ρ D (cylGradient z₀) + cylScaledHolderOn α ρ D (weightedHessian z₀) +
          cylScaledHolderOn α ρ D z₁ + cylScaledHolderOn α ρ D (rCylGradient z₁) +
            cylScaledHolderOn α ρ D (rSqCylHessian z₁) ≤ ENNReal.ofReal ((J : ℝ) * (S - R) ^ (α : ℝ)) := by
      simpa only [hδr, hJ] using (hFarBound p hp (by simpa only [hδr] using hFp)).2
    obtain ⟨Q, W, hQ, hW, hH⟩ := exists_normalized_high_jet_bound_of_localization_cover A hsphere
      hRS hδ₁ α hδα q J
      (fun p hp _ => by simpa only [hδr, hJ] using (hNearBound p hp).1)
      (fun p hp hFp => by simpa only [hδr, hJ] using
        (hFarBound p hp (by simpa only [hδr] using hFp)).1)
    have hG₀ := cylHolder_le_of_tangentialLocalization_cover hRS hδ₁ α hδα (cylGradient z₀) J
      (fun p hp _ => (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans (hLowNear p hp))
      (fun p hp hFp => (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans (hLowFar p hp hFp))
    have hH₀ := cylHolder_le_of_tangentialLocalization_cover hRS hδ₁ α hδα (weightedHessian z₀) J
      (fun p hp _ => (le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans (hLowNear p hp))
      (fun p hp hFp => (le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans (hLowFar p hp hFp))
    have hV₁ := cylHolder_le_of_tangentialLocalization_cover hRS hδ₁ α hδα z₁ J
      (fun p hp _ => (le_add_self.trans (le_self_add.trans le_self_add)).trans (hLowNear p hp))
      (fun p hp hFp => (le_add_self.trans (le_self_add.trans le_self_add)).trans (hLowFar p hp hFp))
    have hG₁ := cylHolder_le_of_tangentialLocalization_cover hRS hδ₁ α hδα (rCylGradient z₁) J
      (fun p hp _ => (le_add_self.trans le_self_add).trans (hLowNear p hp))
      (fun p hp hFp => (le_add_self.trans le_self_add).trans (hLowFar p hp hFp))
    have hH₁ := cylHolder_le_of_tangentialLocalization_cover hRS hδ₁ α hδα (rSqCylHessian z₁) J
      (fun p hp _ => le_add_self.trans (hLowNear p hp))
      (fun p hp hFp => le_add_self.trans (hLowFar p hp hFp))
    refine ⟨Q, W, hQ, hW, (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hH hG₀) hH₀) hV₁) hG₁) hH₁).trans_eq ?_⟩
    simp only [J, ENNReal.coe_mul, ENNReal.coe_ofNat]
    ring
  · exact ⟨0, fun A hA => (hModel ⟨A, hA⟩).elim⟩

end Schauder.Analyticity
