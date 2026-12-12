import Schauder.Analysis.Holder.CylinderHolderBound

/-!
# Hölder scaling and patching for localization along the spine

The rescaling agrees with the joint distance in Proposition 2.10. The
patching bound is the last step of the covering in Lemma 2.11, once the
local estimates control all close pairs.
-/

namespace Schauder.Analyticity

open Set
open scoped ENNReal NNReal

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Cylindrical coordinates centered at the spine point `(0, y₀)`. -/
def spineRescale (y₀ : Vec n) (ρ : ℝ) (p : Point n) : Point n :=
  (ρ * p.1, y₀ + ρ • p.2)

theorem jointDist_spineRescale (y₀ : Vec n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p q : Point n) : jointDist (spineRescale y₀ ρ p) (spineRescale y₀ ρ q) =
      ρ * jointDist p q := by
  simp only [jointDist, spineRescale, ← mul_sub, abs_mul, abs_of_nonneg hρ,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hρ, mul_add]

/-- A centered cylinder fits in the larger cylinder when its radius fits
between the center and the axial boundary. -/
theorem mapsTo_spineRescale_cylinder (y₀ : Vec n) {ρ R S : ℝ} (hρ : 0 < ρ)
    (hfit : ‖y₀‖ + ρ * R ≤ S) :
    MapsTo (spineRescale y₀ ρ) (cylinder n R) (cylinder n S) := by
  intro p hp
  refine ⟨⟨mul_pos hρ hp.1.1, ?_⟩, ?_⟩
  · exact (mul_lt_mul_of_pos_left hp.1.2 hρ).trans_le
      ((le_add_of_nonneg_left (norm_nonneg y₀)).trans hfit)
  · rw [Metric.mem_ball, dist_zero_right]
    have hp₂ : ‖p.2‖ < R := by simpa only [dist_zero_right] using
      (show dist p.2 0 < R from hp.2)
    calc
      _ ≤ ‖y₀‖ + ‖ρ • p.2‖ := norm_add_le _ _
      _ = ‖y₀‖ + ρ * ‖p.2‖ := by rw [norm_smul, Real.norm_of_nonneg hρ.le]
      _ < ‖y₀‖ + ρ * R := by
        have h := mul_lt_mul_of_pos_left hp₂ hρ
        linarith only [h]
      _ ≤ S := hfit

/-- The two terms in the rescaled Hölder estimate, with the factor
`ρ ^ α` on increments only. The hypotheses can be applied componentwise
in the angular Hilbert targets or the two low-mode targets. -/
theorem cylHolder_spineRescale_le (α : ℝ≥0) (R S : ℝ) (u : Point n → E)
    (y₀ : Vec n) {ρ : ℝ} (hρ : 0 < ρ) (hfit : ‖y₀‖ + ρ * R ≤ S)
    (A B : ℝ≥0)
    (hA : ∀ p ∈ cylinder n S, ‖u p‖ ≤ (A : ℝ))
    (hB : ∀ p ∈ cylinder n S, ∀ q ∈ cylinder n S,
      ‖u p - u q‖ ≤ (B : ℝ) * jointDist p q ^ (α : ℝ)) :
    cylHolder α R (u ∘ spineRescale y₀ ρ) ≤
      (A : ℝ≥0∞) + (B : ℝ≥0∞) * ENNReal.ofReal (ρ ^ (α : ℝ)) := by
  let c : ℝ≥0 := ⟨ρ ^ (α : ℝ), Real.rpow_nonneg hρ.le _⟩
  have hc : ENNReal.ofReal (ρ ^ (α : ℝ)) = (c : ℝ≥0∞) := by
    change ENNReal.ofReal (c : ℝ) = (c : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  have hmap := mapsTo_spineRescale_cylinder y₀ hρ hfit
  have h := cylHolder_le_of_pointwise α R (u ∘ spineRescale y₀ ρ) A (B * c)
    (fun p hp => hA _ (hmap hp)) (fun p hp q hq => by
      calc
        ‖u (spineRescale y₀ ρ p) - u (spineRescale y₀ ρ q)‖ ≤
            (B : ℝ) * jointDist (spineRescale y₀ ρ p) (spineRescale y₀ ρ q) ^ (α : ℝ) :=
          hB _ (hmap hp) _ (hmap hq)
        _ = _ := by
          have hD : 0 ≤ jointDist p q := add_nonneg (abs_nonneg _) (norm_nonneg _)
          rw [jointDist_spineRescale y₀ hρ.le, Real.mul_rpow hρ.le hD]
          rw [NNReal.coe_mul]
          change (B : ℝ) * (ρ ^ (α : ℝ) * jointDist p q ^ (α : ℝ)) =
            ((B : ℝ) * ρ ^ (α : ℝ)) * jointDist p q ^ (α : ℝ)
          ring)
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, hc] using h

/-- Uniform local size bounds of order `d ^ α` and increment bounds for
pairs closer than `d` yield the global cylinder norm. Far pairs are
controlled directly by the two size bounds. -/
theorem cylHolder_le_of_local_bounds (α : ℝ≥0) (R : ℝ) (u : Point n → E)
    {d : ℝ} (hd : 0 < d) (K : ℝ≥0)
    (hsize : ∀ p ∈ cylinder n R, ‖u p‖ ≤ (K : ℝ) * d ^ (α : ℝ))
    (hclose : ∀ p ∈ cylinder n R, ∀ q ∈ cylinder n R, jointDist p q < d →
      ‖u p - u q‖ ≤ (K : ℝ) * jointDist p q ^ (α : ℝ)) :
    cylHolder α R u ≤
      (K : ℝ≥0∞) * (ENNReal.ofReal (d ^ (α : ℝ)) + 2) := by
  let c : ℝ≥0 := ⟨d ^ (α : ℝ), Real.rpow_nonneg hd.le _⟩
  have hc : ENNReal.ofReal (d ^ (α : ℝ)) = (c : ℝ≥0∞) := by
    change ENNReal.ofReal (c : ℝ) = (c : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  have h := cylHolder_le_of_pointwise α R u (K * c) (K * 2)
    (fun p hp => hsize p hp) (fun p hp q hq => by
      have hD : 0 ≤ jointDist p q := add_nonneg (abs_nonneg _) (norm_nonneg _)
      simp only [NNReal.coe_mul, NNReal.coe_ofNat]
      by_cases hnear : jointDist p q < d
      · exact (hclose p hp q hq hnear).trans
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right K.coe_nonneg (by norm_num))
            (Real.rpow_nonneg hD _))
      · have hdD : d ^ (α : ℝ) ≤ jointDist p q ^ (α : ℝ) :=
          Real.rpow_le_rpow hd.le (le_of_not_gt hnear) α.coe_nonneg
        calc
          ‖u p - u q‖ ≤ ‖u p‖ + ‖u q‖ := norm_sub_le _ _
          _ ≤ (K : ℝ) * d ^ (α : ℝ) + (K : ℝ) * d ^ (α : ℝ) :=
            add_le_add (hsize p hp) (hsize q hq)
          _ = ((K : ℝ) * 2) * d ^ (α : ℝ) := by ring
          _ ≤ ((K : ℝ) * 2) * jointDist p q ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left hdD (by positivity))
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat, mul_add,
    hc] using h

end

end Schauder.Analyticity
