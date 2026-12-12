import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationCover
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationNorms

/-!
# Combining local Hölder estimates in the tangential localization cover
-/

namespace Schauder.Analyticity

open Metric Set
open scoped ENNReal NNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The value bound follows from the supremum component of the local norm. -/
theorem norm_le_of_cylScaledHolderOn_le {α : ℝ≥0} {ρ B : ℝ} (hB : 0 ≤ B)
    {D : Set (Point n)} {u : Point n → E}
    (h : cylScaledHolderOn α ρ D u ≤ ENNReal.ofReal B) {p : Point n} (hp : p ∈ D) :
    ‖u p‖ ≤ B := by
  have hsup : ENNReal.ofReal ‖u p‖ ≤ cylSupOn D u := by
    unfold cylSupOn
    exact le_iSup_of_le (⟨p, hp⟩ : D) le_rfl
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp
    (hsup.trans ((le_add_of_nonneg_right bot_le).trans h))

/-- Extract the increment estimate, paying only the inverse Hölder
power of the scale used to define the local norm. -/
theorem norm_sub_le_of_cylScaledHolderOn_le {α : ℝ≥0} {ρ B : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) {D : Set (Point n)} {u : Point n → E}
    (h : cylScaledHolderOn α ρ D u ≤ ENNReal.ofReal B)
    {p q : Point n} (hp : p ∈ D) (hq : q ∈ D) :
    ‖u p - u q‖ ≤ (B / ρ ^ (α : ℝ)) * jointDist p q ^ (α : ℝ) := by
  by_cases hpq : p = q
  · subst q
    rw [sub_self, norm_zero]
    exact mul_nonneg (div_nonneg hB (Real.rpow_nonneg hρ.le _))
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _)
  let x : D := ⟨p, hp⟩
  let y : D := ⟨q, hq⟩
  have hxy : x ≠ y := fun hxy => hpq (congrArg Subtype.val hxy)
  have hd : 0 < jointDist p q := by
    unfold jointDist
    by_cases hr : p.1 = q.1
    · have htan : p.2 ≠ q.2 := fun htan => hpq (Prod.ext hr htan)
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (norm_pos_iff.mpr (sub_ne_zero.mpr htan))
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr hr)) (norm_nonneg _)
  have hsem : ENNReal.ofReal (ρ ^ (α : ℝ) * (‖u p - u q‖ / jointDist p q ^ (α : ℝ))) ≤
      cylScaledHolderOn α ρ D u := by
    unfold cylScaledHolderOn
    calc
      _ ≤ ⨆ p : D, ⨆ q : D, ⨆ (_ : p ≠ q),
          ENNReal.ofReal (ρ ^ (α : ℝ) * (‖u p - u q‖ / jointDist p.val q.val ^ (α : ℝ))) := by
        apply le_iSup_of_le x
        apply le_iSup_of_le y
        exact le_iSup_of_le hxy le_rfl
      _ ≤ _ := le_add_of_nonneg_left bot_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff hB).mp (hsem.trans h)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mp
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hρ _)).mpr
  rwa [mul_comm]

/-- Uniform local estimates on the actual near-spine and off-spine output
domains give a global cylinder Hölder estimate. The constant accounts for
the smallest close-pair scale and is independent of the localization gap. -/
theorem cylHolder_le_of_tangentialLocalization_cover
    {R S : ℝ} (hRS : R < S) (hd₁ : S - R ≤ 1) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (u : Point n → E) (K : ℝ≥0) :
    let d := S - R
    (∀ p ∈ cylinder n R, p.1 < d / 8 →
      cylScaledHolderOn α (d / 2) (spineRescale p.2 (d / 2) '' cylinder n (1 / 2)) u ≤
        ENNReal.ofReal ((K : ℝ) * d ^ (α : ℝ))) →
    (∀ p ∈ cylinder n R, d / 8 ≤ p.1 →
      cylScaledHolderOn α (d / 16)
        (spineBaseChart n '' ball ((spineBaseChart n).symm p) (d / 16 * (1 / 16))) u ≤
        ENNReal.ofReal ((K : ℝ) * d ^ (α : ℝ))) →
    cylHolder α R u ≤ (1536 : ℝ≥0∞) * (K : ℝ≥0∞) := by
  intro d hNear hFar
  let δ := d / 512
  let K' : ℝ≥0 := 512 * K
  have hd : 0 < d := sub_pos.mpr hRS
  have hδ : 0 < δ := div_pos hd (by norm_num)
  have hKd : 0 ≤ (K : ℝ) * d ^ (α : ℝ) :=
    mul_nonneg K.coe_nonneg (Real.rpow_nonneg hd.le _)
  have h512 : (512 : ℝ) ^ (α : ℝ) ≤ 512 := by
    calc
      _ ≤ (512 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
      _ = _ := Real.rpow_one _
  have hScale {ρ : ℝ} (hρ : 0 < ρ) (hfit : d ≤ 512 * ρ) :
      (K : ℝ) * d ^ (α : ℝ) ≤ (K' : ℝ) * ρ ^ (α : ℝ) := by
    have hPow : d ^ (α : ℝ) ≤ 512 * ρ ^ (α : ℝ) := by
      calc
        _ ≤ (512 * ρ) ^ (α : ℝ) := Real.rpow_le_rpow hd.le hfit α.coe_nonneg
        _ = (512 : ℝ) ^ (α : ℝ) * ρ ^ (α : ℝ) := Real.mul_rpow (by norm_num) hρ.le
        _ ≤ _ := mul_le_mul_of_nonneg_right h512 (Real.rpow_nonneg hρ.le _)
    calc
      _ ≤ (K : ℝ) * (512 * ρ ^ (α : ℝ)) := mul_le_mul_of_nonneg_left hPow K.coe_nonneg
      _ = _ := by simp only [K', NNReal.coe_mul, NNReal.coe_ofNat]; ring
  have hSupScale : (K : ℝ) * d ^ (α : ℝ) ≤ (K' : ℝ) * δ ^ (α : ℝ) :=
    hScale hδ (by dsimp [δ]; linarith only [hd])
  have hLocal {ρ : ℝ} (hρ : 0 < ρ) (hfit : d ≤ 512 * ρ)
      {D : Set (Point n)}
      (hNorm : cylScaledHolderOn α ρ D u ≤ ENNReal.ofReal ((K : ℝ) * d ^ (α : ℝ)))
      {p q : Point n} (hp : p ∈ D) (hq : q ∈ D) :
      ‖u p‖ ≤ (K' : ℝ) * δ ^ (α : ℝ) ∧
      ‖u p - u q‖ ≤ (K' : ℝ) * jointDist p q ^ (α : ℝ) := by
    refine ⟨(norm_le_of_cylScaledHolderOn_le hKd hNorm hp).trans hSupScale, ?_⟩
    refine (norm_sub_le_of_cylScaledHolderOn_le hρ hKd hNorm hp hq).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (Real.rpow_pos_of_pos hρ _)).mpr (hScale hρ hfit))
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _)
  have hPair (p : Point n) (hp : p ∈ cylinder n R) (q : Point n) (hq : q ∈ cylinder n R)
      (hClose : jointDist p q ≤ δ) :
      ‖u p‖ ≤ (K' : ℝ) * δ ^ (α : ℝ) ∧
      ‖u p - u q‖ ≤ (K' : ℝ) * jointDist p q ^ (α : ℝ) := by
    rcases tangentialLocalization_close_pair_cover hRS hp hq hClose with hN | hF
    · rcases hN with ⟨hpNear, _, hpMem, hqMem⟩
      exact hLocal (by positivity) (by linarith only [hd]) (hNear p hp hpNear) hpMem hqMem
    · rcases hF with ⟨hpFar, _, hpBall, hqBall, _, _⟩
      have hpMem : p ∈ spineBaseChart n '' ball ((spineBaseChart n).symm p) (d / 16 * (1 / 16)) :=
        ⟨(spineBaseChart n).symm p, hpBall, (spineBaseChart n).apply_symm_apply p⟩
      have hqMem : q ∈ spineBaseChart n '' ball ((spineBaseChart n).symm p) (d / 16 * (1 / 16)) :=
        ⟨(spineBaseChart n).symm q, hqBall, (spineBaseChart n).apply_symm_apply q⟩
      exact hLocal (by positivity) (by linarith only [hd]) (hFar p hp hpFar) hpMem hqMem
  have hPatch := cylHolder_le_of_local_bounds α R u hδ K'
    (fun p hp => (hPair p hp p hp (by simpa only [jointDist, sub_self, abs_zero, norm_zero,
      zero_add] using hδ.le)).1)
    (fun p hp q hq hClose => (hPair p hp q hq hClose.le).2)
  have hd₁' : d ≤ 1 := hd₁
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith only [hd₁']
  have hPow₁ : ENNReal.ofReal (δ ^ (α : ℝ)) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (Real.rpow_le_one hδ.le hδ₁ α.coe_nonneg)
  calc
    _ ≤ (K' : ℝ≥0∞) * (ENNReal.ofReal (δ ^ (α : ℝ)) + 2) := hPatch
    _ ≤ (K' : ℝ≥0∞) * (1 + 2) := by gcongr
    _ = _ := by simp only [K', ENNReal.coe_mul, ENNReal.coe_ofNat]; ring

end Schauder.Analyticity
