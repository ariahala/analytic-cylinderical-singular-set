import Schauder.HarmonicMapFixedEstimate

namespace Schauder

open scoped InnerProductSpace

theorem inner_hmRotationMode_eq (θ : hmSphere) (c b : Vec 3) :
    ⟪hmRotationMode c θ, hmRotationMode b θ⟫_ℝ =
      ⟪c, b⟫_ℝ - ⟪c, θ.val⟫_ℝ * ⟪b, θ.val⟫_ℝ := by
  have innerCoords (a d : Vec 3) :
      ⟪a, d⟫_ℝ = a 0 * d 0 + a 1 * d 1 + a 2 * d 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
    <;> ring
  have hgram :
      ⟪hmRotationMode c θ, hmRotationMode b θ⟫_ℝ =
        ⟪θ.val, θ.val⟫_ℝ * ⟪c, b⟫_ℝ -
          ⟪c, θ.val⟫_ℝ * ⟪b, θ.val⟫_ℝ := by
    simp only [innerCoords]
    dsimp [hmRotationMode]
    ring
  have hnorm : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property
  have hunit : ⟪θ.val, θ.val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  rw [hgram, hunit, one_mul]

end Schauder
