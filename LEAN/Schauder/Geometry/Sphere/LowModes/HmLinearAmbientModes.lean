import Schauder.Geometry.Sphere.LowModes.HmRotationProjection

namespace Schauder

open scoped InnerProductSpace

noncomputable section

/-- The ambient linear function paired with `c` gives the translation generator
after tangent projection. The rotation generator uses `c × θ`; crossing `θ`
with the projected gradient instead has the opposite sign. -/
theorem hm_linear_ambient_mode_identification (θ : hmSphere) (c : Vec 3) :
    (∀ v : Vec 3,
      fderiv ℝ (fun x : Vec 3 => ⟪c, x⟫_ℝ) θ.val (hmTangentProjection θ v) =
        ⟪hmTangentProjection θ c, v⟫_ℝ) ∧
    hmRotationMode (hmTangentProjection θ c) θ = hmRotationMode c θ := by
  constructor
  · intro v
    let L : Vec 3 →L[ℝ] ℝ := innerSL ℝ c
    have hderiv : fderiv ℝ (fun x : Vec 3 => ⟪c, x⟫_ℝ) θ.val = L := by
      change fderiv ℝ (⇑L) θ.val = L
      exact L.hasFDerivAt.fderiv
    rw [hderiv]
    change ⟪c, hmTangentProjection θ v⟫_ℝ = ⟪hmTangentProjection θ c, v⟫_ℝ
    simp only [hmTangentProjection, inner_sub_right, inner_sub_left,
      real_inner_smul_right, real_inner_smul_left]
    simp only [real_inner_comm v θ.val]
    rw [mul_comm ⟪v, θ.val⟫_ℝ ⟪c, θ.val⟫_ℝ]
  · exact hmRotationMode_tangentProjection θ c

end

end Schauder
