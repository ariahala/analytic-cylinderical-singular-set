import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-! Interpolation with an arbitrarily small coefficient on the highest Sobolev norm. -/

namespace Schauder

open MeasureTheory FourierTransform
open scoped SchwartzMap ENNReal

/-- Absorb an intermediate Sobolev norm into the highest norm plus a
multiple of the (L^2) norm. This is the estimate needed for lower-order
terms arising from localization. -/
theorem exists_schwartz_sobolev_norm_le_add {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {t s ε : ℝ} (ht : 0 ≤ t) (hts : t < s) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), F),
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ ≤
        ε * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ +
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ := by
  let δ := (s - t) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let R := max 1 ((ε⁻¹) ^ (δ⁻¹))
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let C := R ^ (t / 2)
  have hC : 0 ≤ C := Real.rpow_nonneg hR.le _
  have hweight (x : ℝ) (hx : 0 < x) : x ^ (t / 2) ≤ ε * x ^ (s / 2) + C := by
    by_cases hxR : R ≤ x
    · have hεx : ε⁻¹ ≤ x ^ δ := by
        calc
          ε⁻¹ = (((ε⁻¹) ^ (δ⁻¹)) ^ δ) := by
            rw [← Real.rpow_mul (inv_nonneg.mpr hε.le), inv_mul_cancel₀ hδ.ne',
              Real.rpow_one]
          _ ≤ x ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr hε.le) _)
            ((le_max_right _ _).trans hxR) hδ.le
      have hprod : 1 ≤ ε * x ^ δ := by
        simpa only [mul_inv_cancel₀ hε.ne'] using mul_le_mul_of_nonneg_left hεx hε.le
      have hmul : x ^ (t / 2) ≤ x ^ (t / 2) * (ε * x ^ δ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hx.le _)
      have hsplit : t / 2 + δ = s / 2 := by dsimp [δ]; ring
      calc
        _ ≤ x ^ (t / 2) * (ε * x ^ δ) := hmul
        _ = ε * x ^ (s / 2) := by rw [← hsplit, Real.rpow_add hx]; ring
        _ ≤ _ := le_add_of_nonneg_right hC
    · exact (Real.rpow_le_rpow hx.le (le_of_not_ge hxR) (div_nonneg ht (by norm_num))).trans
        (le_add_of_nonneg_left (mul_nonneg hε.le (Real.rpow_nonneg hx.le _)))
  refine ⟨C, hC, fun u => ?_⟩
  let W (a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : F :=
    (((1 + ‖ξ‖ ^ 2) ^ (a / 2) : ℝ) : ℂ) • 𝓕 u ξ
  have hW (a : ℝ) : MemLp (W a) 2 volume :=
    SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier a u 2
  let S (a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ := ‖W a ξ‖
  have hS (a : ℝ) : MemLp (S a) 2 volume := (hW a).norm
  have hnorm (a : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
      S a ξ = (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖𝓕 u ξ‖ := by
    have hweight_nonneg : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (a / 2) :=
      Real.rpow_nonneg (by positivity) _
    simp only [S, W, norm_smul, Complex.norm_real, Real.norm_of_nonneg hweight_nonneg]
  have hpt (ξ : EuclideanSpace ℝ (Fin n)) :
      ‖W t ξ‖ ≤ (ε • S s + C • S 0) ξ := by
    change S t ξ ≤ ε * S s ξ + C * S 0 ξ
    rw [hnorm, hnorm, hnorm, zero_div, Real.rpow_zero, one_mul]
    calc
      _ ≤ (ε * (1 + ‖ξ‖ ^ 2) ^ (s / 2) + C) * ‖𝓕 u ξ‖ :=
        mul_le_mul_of_nonneg_right (hweight _ (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  simp only [SchwartzMap.norm_toBesselPotentialSpaceCLM, toReal_eLpNorm]
  change lpNorm (W t) 2 volume ≤ ε * lpNorm (W s) 2 volume + C * lpNorm (W 0) 2 volume
  calc
    _ ≤ lpNorm (ε • S s + C • S 0) 2 volume :=
      lpNorm_mono_real (((hS s).const_smul ε).add ((hS 0).const_smul C)) hpt
    _ ≤ lpNorm (ε • S s) 2 volume + lpNorm (C • S 0) 2 volume :=
      lpNorm_add_le ((hS s).const_smul ε) (by norm_num)
    _ = _ := by
      rw [lpNorm_const_smul, lpNorm_const_smul]
      simp only [S, lpNorm_norm (hW s).aestronglyMeasurable, lpNorm_norm (hW 0).aestronglyMeasurable,
        coe_nnNorm, Real.norm_of_nonneg hε.le, Real.norm_of_nonneg hC]

end Schauder
