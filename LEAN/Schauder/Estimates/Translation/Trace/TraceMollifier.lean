import Schauder.Basic

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open MeasureTheory
open scoped NNReal

noncomputable section

variable {n : ℕ}

/-- Mollify the trace in the tangential variables at the scale given by the radial coordinate. -/
def traceMollify (φ : ContDiffBump (0 : Vec n)) (F : Vec n → E)
    (p : Point n) : E :=
  ∫ ζ : Vec n, φ.normed volume ζ • F (p.2 - p.1 • ζ)

/-- At radius zero, mollification returns the original trace value. -/
theorem traceMollify_zero (φ : ContDiffBump (0 : Vec n)) (F : Vec n → E)
    (y : Vec n) : traceMollify φ F (0, y) = F y := by
  simpa only [traceMollify, zero_smul, sub_zero] using
    (φ.integral_normed_smul volume (F y))

private theorem traceMollify_integrable (φ : ContDiffBump (0 : Vec n))
    {F : Vec n → E} (hF : Continuous F) (p : Point n) :
    Integrable (fun ζ : Vec n => φ.normed volume ζ • F (p.2 - p.1 • ζ)) := by
  have hshift : Continuous (fun ζ : Vec n => p.2 - p.1 • ζ) :=
    continuous_const.sub (continuous_id.const_smul p.1)
  refine (φ.continuous_normed.smul (hF.comp hshift)).integrable_of_hasCompactSupport ?_
  have hcompact : HasCompactSupport (φ.normed (volume : Measure (Vec n))) :=
    φ.hasCompactSupport_normed
  apply hcompact.smul_right

private theorem traceMollify_shift_norm_le (p q : Point n) {ζ : Vec n}
    (hζ : ‖ζ‖ ≤ 1) :
    ‖(p.2 - p.1 • ζ) - (q.2 - q.1 • ζ)‖ ≤ jointDist p q := by
  have hsub : (p.2 - p.1 • ζ) - (q.2 - q.1 • ζ) =
      (p.2 - q.2) - (p.1 - q.1) • ζ := by
    rw [sub_smul]
    abel
  calc
    ‖(p.2 - p.1 • ζ) - (q.2 - q.1 • ζ)‖
        = ‖(p.2 - q.2) - (p.1 - q.1) • ζ‖ := by rw [hsub]
    _ ≤ ‖p.2 - q.2‖ + ‖(p.1 - q.1) • ζ‖ := norm_sub_le _ _
    _ = ‖p.2 - q.2‖ + |p.1 - q.1| * ‖ζ‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖p.2 - q.2‖ + |p.1 - q.1| * 1 :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hζ (abs_nonneg _))
    _ = jointDist p q := by simp [jointDist, add_comm]

/-- A bump supported in the unit ball preserves the trace's Hölder constant
for the joint radial and tangential distance. -/
theorem traceMollify_holder (φ : ContDiffBump (0 : Vec n)) (hφ : φ.rOut ≤ 1)
    (K α : ℝ≥0) (hα : 0 < α) (_hα₁ : α < 1) {F : Vec n → E}
    (hF : HolderWith K α F) (p q : Point n) :
    ‖traceMollify φ F p - traceMollify φ F q‖ ≤
      (K : ℝ) * jointDist p q ^ (α : ℝ) := by
  have hFc : Continuous F := hF.continuous hα
  unfold traceMollify
  rw [← integral_sub (traceMollify_integrable φ hFc p) (traceMollify_integrable φ hFc q)]
  calc
    _ ≤ ∫ ζ : Vec n, φ.normed volume ζ * ((K : ℝ) * jointDist p q ^ (α : ℝ)) := by
      refine norm_integral_le_of_norm_le
        ((φ.integrable_normed (μ := volume)).mul_const _) ?_
      refine Filter.Eventually.of_forall fun ζ => ?_
      by_cases hζ : ζ ∈ Function.support (φ.normed volume)
      · rw [φ.support_normed_eq] at hζ
        have hζnorm : ‖ζ‖ < φ.rOut := by
          simpa only [Metric.mem_ball, dist_zero_right] using hζ
        have hshift := traceMollify_shift_norm_le p q (hζnorm.le.trans hφ)
        have hdiff : ‖F (p.2 - p.1 • ζ) - F (q.2 - q.1 • ζ)‖ ≤
            (K : ℝ) * jointDist p q ^ (α : ℝ) := by
          calc
            _ ≤ (K : ℝ) * ‖(p.2 - p.1 • ζ) - (q.2 - q.1 • ζ)‖ ^ (α : ℝ) := by
              simpa only [dist_eq_norm] using
                hF.dist_le (p.2 - p.1 • ζ) (q.2 - q.1 • ζ)
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hshift (NNReal.coe_nonneg α))
              (NNReal.coe_nonneg K)
        rw [← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (φ.nonneg_normed ζ)]
        exact mul_le_mul_of_nonneg_left hdiff (φ.nonneg_normed ζ)
      · have hzero : φ.normed volume ζ = 0 := by
          by_contra hne
          exact hζ (Function.mem_support.mpr hne)
        simp only [hzero, zero_smul, sub_self, norm_zero, zero_mul, le_refl]
    _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- The mollified trace differs from the original trace by at most `K r^α`. -/
theorem traceMollify_approx (φ : ContDiffBump (0 : Vec n)) (hφ : φ.rOut ≤ 1)
    (K α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) {F : Vec n → E}
    (hF : HolderWith K α F) (r : ℝ) (hr : 0 ≤ r) (y : Vec n) :
    ‖traceMollify φ F (r, y) - F y‖ ≤ (K : ℝ) * r ^ (α : ℝ) := by
  simpa only [traceMollify_zero, jointDist, sub_zero, sub_self, norm_zero, add_zero,
    abs_of_nonneg hr] using
    traceMollify_holder φ hφ K α hα hα₁ hF (r, y) (0, y)

end

end Schauder
