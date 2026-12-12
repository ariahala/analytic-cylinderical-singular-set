import Schauder.Geometry.Sphere.LowModes.HmRotationGram

namespace Schauder

open scoped BigOperators InnerProductSpace

/-- The coordinate rotation fields give a Parseval frame on the tangent plane of the unit sphere. -/
theorem sum_sq_inner_hmRotationMode_eq_norm_sq (θ : hmSphere) (w : Vec 3)
    (hw : ⟪w, θ.val⟫_ℝ = 0) :
    (∑ a : Fin 3,
      (⟪hmRotationMode (EuclideanSpace.single a 1 : Vec 3) θ, w⟫_ℝ) ^ 2) =
      ‖w‖ ^ 2 := by
  have hcoord₀ (c : Vec 3) :
      hmRotationMode c θ 0 = c 1 * θ.val 2 - c 2 * θ.val 1 := rfl
  have hcoord₁ (c : Vec 3) :
      hmRotationMode c θ 1 = c 2 * θ.val 0 - c 0 * θ.val 2 := rfl
  have hcoord₂ (c : Vec 3) :
      hmRotationMode c θ 2 = c 0 * θ.val 1 - c 1 * θ.val 0 := rfl
  have hsingle (a b : Fin 3) :
      (EuclideanSpace.single a 1 : Vec 3) b = if b = a then 1 else 0 := by
    change (Pi.single a (1 : ℝ) : Fin 3 → ℝ) b = _
    by_cases h : b = a
    · subst b
      simp
    · have h' : a ≠ b := Ne.symm h
      simp [Pi.single_apply, h, h']
  have hpair (a : Fin 3) :
      ⟪hmRotationMode (EuclideanSpace.single a 1 : Vec 3) θ, w⟫_ℝ =
        -(hmRotationMode w θ a) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
    fin_cases a <;>
      simp (config := { decide := true })
        [hcoord₀, hcoord₁, hcoord₂, hsingle] <;> ring
  calc
    (∑ a : Fin 3,
        (⟪hmRotationMode (EuclideanSpace.single a 1 : Vec 3) θ, w⟫_ℝ) ^ 2) =
        ∑ a : Fin 3, (hmRotationMode w θ a) ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          rw [hpair a, neg_sq]
    _ = ⟪hmRotationMode w θ, hmRotationMode w θ⟫_ℝ := by
          simp only [PiLp.inner_apply, Real.inner_apply, pow_two]
    _ = ‖w‖ ^ 2 := by
          rw [inner_hmRotationMode_eq, hw, zero_mul, sub_zero, real_inner_self_eq_norm_sq]

end Schauder
