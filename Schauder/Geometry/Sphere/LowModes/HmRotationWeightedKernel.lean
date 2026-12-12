import Schauder.Geometry.Sphere.LowModes.HmShiftedWeightedRotation
import Schauder.Geometry.Sphere.LowModes.HmTranslationWeightedTrace

namespace Schauder

open scoped BigOperators InnerProductSpace

noncomputable section

/-- The order-two weighted trace plus the value jet vanishes on a rotation mode. -/
theorem LinkAtlas.hm_rotation_weighted_shifted_trace_eq_zero
    (P : LinkAtlas 2 hmSphere) (c : Vec 3) (i : Fin P.count)
    (p : Vec 2) (hp : p ∈ P.integrationCell i) :
    (∑ a : Fin 3, hmWeightedJet P (s := 2) (hmRotationMode c)
      ⟨⟨2, by decide⟩, (i, fun _ => a)⟩ p) +
      hmWeightedJet P (s := 2) (hmRotationMode c)
        ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ p = 0 := by
  let u : hmSphere → Vec 3 := fun θ => hmTangentProjection θ c
  have htan (θ : hmSphere) : ⟪u θ, θ.val⟫_ℝ = 0 := by
    have hn : ‖θ.val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property
    have hunit : ⟪θ.val, θ.val⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hn, one_pow]
    simp only [u, hmTangentProjection, inner_sub_left, real_inner_smul_left,
      hunit, mul_one, sub_self]
  -- Pointwise rotation is `v × θ`, so the radial part of `c` drops out
  -- without changing the sign of the rotation mode.
  have hfield : (fun θ : hmSphere => hmRotationMode (u θ) θ) = hmRotationMode c := by
    funext θ
    ext j
    fin_cases j <;>
      simp [u, hmRotationMode, hmTangentProjection, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] <;> ring
  let shifted (v : hmSphere → Vec 3) :=
    -(∑ a : Fin 3, hmWeightedJet P (s := 2) v
      ⟨⟨2, by decide⟩, (i, fun _ => a)⟩ p) -
      hmWeightedJet P (s := 2) v ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ p
  have htranslation : shifted u = 0 := by
    dsimp only [shifted, u]
    rw [P.sum_hmWeightedJet_two_translation c i p, neg_neg, sub_self]
  have hzero : hmRotationMode 0 (P.param i p) = 0 := by
    ext j
    fin_cases j <;> simp [hmRotationMode, PiLp.zero_apply]
  have hrotate := P.hmShiftedWeightedTrace_rotate u htan i p hp
  change shifted (fun θ : hmSphere => hmRotationMode (u θ) θ) =
    hmRotationMode (shifted u) (P.param i p) at hrotate
  rw [hfield, htranslation, hzero] at hrotate
  dsimp only [shifted] at hrotate
  rw [sub_eq_zero] at hrotate
  rw [← hrotate, add_neg_cancel]

end

end Schauder
