import Schauder.Basic

namespace Schauder

open scoped NNReal

/-- Radial size and near-pair bounds give a joint Hölder bound whenever
the distance between two points controls the difference of their radii. -/
theorem holder_of_radial_scale_bounds {X E : Type*} [NormedAddCommGroup E]
    (H : X → E) (S : Set X) (r : X → ℝ) (D : X → X → ℝ) (α : ℝ≥0)
    (hα₁ : α ≤ 1) (M L : ℝ) (hM : 0 ≤ M) (hL : 1 ≤ L)
    (hr : ∀ p ∈ S, 0 ≤ r p) (hdist : ∀ p q, |r p - r q| ≤ D p q)
    (hsize : ∀ p ∈ S, ‖H p‖ ≤ M * r p ^ (α : ℝ))
    (hnear : ∀ p ∈ S, ∀ q ∈ S, L * D p q < r p →
      ‖H p - H q‖ ≤ M * D p q ^ (α : ℝ)) :
    ∀ p ∈ S, ∀ q ∈ S, ‖H p - H q‖ ≤ ((2 * L + 1) * M) * D p q ^ (α : ℝ) := by
  intro p hp q hq
  let d : ℝ := D p q
  change ‖H p - H q‖ ≤ ((2 * L + 1) * M) * d ^ (α : ℝ)
  have hdiff : |r p - r q| ≤ d := hdist p q
  have hd : 0 ≤ d := (abs_nonneg _).trans hdiff
  have hdα : 0 ≤ d ^ (α : ℝ) := Real.rpow_nonneg hd _
  by_cases hclose : L * d < r p
  · have hfactor : M ≤ (2 * L + 1) * M := by
      have hfactor₁ : (1 : ℝ) ≤ 2 * L + 1 := by linarith only [hL]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor₁ hM
    exact (hnear p hp q hq hclose).trans (mul_le_mul_of_nonneg_right hfactor hdα)
  · have hpFar : r p ≤ L * d := le_of_not_gt hclose
    have hqFar : r q ≤ (L + 1) * d := by
      have habs := neg_abs_le (r p - r q)
      calc
        r q ≤ r p + d := by linarith only [habs, hdiff]
        _ ≤ L * d + d := by linarith only [hpFar]
        _ = (L + 1) * d := by ring
    have hαle : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁
    have scale_pow (r A : ℝ) (hr : 0 ≤ r) (hA : 1 ≤ A) (hrA : r ≤ A * d) :
        r ^ (α : ℝ) ≤ A * d ^ (α : ℝ) := by
      have hAα : A ^ (α : ℝ) ≤ A := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA hαle
      calc
        r ^ (α : ℝ) ≤ (A * d) ^ (α : ℝ) :=
          Real.rpow_le_rpow hr hrA α.property
        _ = A ^ (α : ℝ) * d ^ (α : ℝ) :=
          Real.mul_rpow (zero_le_one.trans hA) hd
        _ ≤ A * d ^ (α : ℝ) := mul_le_mul_of_nonneg_right hAα hdα
    have hpα := scale_pow (r p) L (hr p hp) hL hpFar
    have hL₁ : 1 ≤ L + 1 := by linarith only [hL]
    have hqα := scale_pow (r q) (L + 1) (hr q hq) hL₁ hqFar
    calc
      ‖H p - H q‖ ≤ ‖H p‖ + ‖H q‖ := norm_sub_le _ _
      _ ≤ M * r p ^ (α : ℝ) + M * r q ^ (α : ℝ) :=
        add_le_add (hsize p hp) (hsize q hq)
      _ ≤ M * (L * d ^ (α : ℝ)) + M * ((L + 1) * d ^ (α : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hpα hM)
          (mul_le_mul_of_nonneg_left hqα hM)
      _ = ((2 * L + 1) * M) * d ^ (α : ℝ) := by ring

/-- Radial size and near-pair Hölder bounds imply a joint Hölder bound with
a constant independent of the target space. -/
theorem joint_holder_of_radial_scale_bounds {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] (H : Point n → E) (R : ℝ) (α : ℝ≥0)
    (_hα₀ : 0 < α) (hα₁ : α ≤ 1) (M L : ℝ) (hM : 0 ≤ M) (hL : 1 ≤ L)
    (hsize : ∀ p ∈ cylinder n R, ‖H p‖ ≤ M * p.1 ^ (α : ℝ))
    (hnear : ∀ p ∈ cylinder n R, ∀ q ∈ cylinder n R,
      L * (jointDist p q : ℝ) < p.1 →
        ‖H p - H q‖ ≤ M * (jointDist p q : ℝ) ^ (α : ℝ)) :
    ∀ p ∈ cylinder n R, ∀ q ∈ cylinder n R,
      ‖H p - H q‖ ≤ ((2 * L + 1) * M) * (jointDist p q : ℝ) ^ (α : ℝ) :=
  holder_of_radial_scale_bounds H (cylinder n R) Prod.fst jointDist α hα₁ M L hM hL
    (fun _ hp => hp.1.1.le) (fun _ _ => le_add_of_nonneg_right (norm_nonneg _)) hsize hnear

end Schauder
