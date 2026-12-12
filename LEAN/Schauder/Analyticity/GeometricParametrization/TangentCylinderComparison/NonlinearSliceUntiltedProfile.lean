import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceTangentCylinder

/-! # The unit slice of an untilted cylinder -/

namespace Schauder.Analyticity

open Metric Set

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*}

/-- At zero tilt the original radial and angular parameters themselves solve
the intersection equation, with the link parameter as label and zero residual. -/
noncomputable def PhysicalAngularSlice.untilted (Γ : Set (Vec d)) (b : B) : PhysicalAngularSlice Γ B :=
  ⟨0,b,fun _ => 1,id,0⟩

theorem PhysicalAngularSlice.untilted_isNormalized [CompactSpace Γ]
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d) (b : B) :
    (untilted Γ b).IsNormalized A hsphere k Θ T
      (tangentHorizontalHeight (0 : Vec n →L[ℝ] Vec d) (fun θ => Θ (b,θ))) 1 (0 : Vec n) := by
  constructor
  · intro θ
    refine ⟨one_pos,Submodule.zero_mem _,?_⟩
    change unitAnnulusPhysicalIntersectionResidual Θ T _ 0 b (1,θ,(0 : Vec n)) (1,θ,0) = 0
    simp [unitAnnulusPhysicalIntersectionResidual,tangentHorizontalHeight,tangentHorizontalGraph,
      tangentHorizontalLinearMap_apply,spineRotationCLM_zero]
  · change unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A 0) = 0
    rw [map_zero,map_zero]

theorem PhysicalAngularSlice.untilted_near (b : B) {η : ℝ} (hη : 0 < η) (θ : Γ) :
    ((untilted Γ b).horizontalRadius θ,(untilted Γ b).horizontalAngle θ,(untilted Γ b).normal θ) ∈
      ball (unitAnnulusPhysicalModel (1,θ,(0 : Vec n))) η :=
  mem_ball_self hη

end Schauder.Analyticity
