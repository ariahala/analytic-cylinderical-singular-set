import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceTangentCylinder

/-! # Physical angular slices from the solved pair of moments -/

namespace Schauder.Analyticity

open Metric Set

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {B : Type*} [CompactSpace Γ]

/-- A physical root in the prescribed small ball has strictly positive
horizontal radius. The ball uses the product metric on radius, angle, and normal. -/
theorem unitAnnulusPhysicalRoot_radius_pos_of_mem_ball
    (x : UnitAnnulusPhysicalBase Γ n) (z : UnitAnnulusPhysicalRoot Γ) {η : ℝ}
    (hη : η ≤ x.1) (hz : z ∈ ball (unitAnnulusPhysicalModel x) η) : 0 < z.1 := by
  have hd : dist z.1 x.1 ≤ dist z (unitAnnulusPhysicalModel x) := le_max_left _ _
  have h := hd.trans_lt (mem_ball.mp hz)
  rw [Real.dist_eq,abs_lt] at h
  linarith only [h.1,hη]

/-- Each solved trial pair and its matched continuous normal determine a
normalized angular slice. The radial and angular correspondence is taken from
the actual physical roots. -/
theorem exists_normalizedPhysicalAngularSlice_of_matchedGauge
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖=1) (k : ℕ)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (h : UnitAnnulusPhysicalBase Γ n → Vec d) (e : Point n)
    (u : Vec d) (b : B) (f : C(Γ,Vec d)) (η : ℝ) (hη : η ≤ e.1)
    (hroot : ∀ θ : Γ, ∃ z ∈ ball (unitAnnulusPhysicalModel (e.1,θ,e.2)) η,
      UnitAnnulusPhysicalIsRoot Θ T h u b (e.1,θ,e.2) z)
    (hmatch : ∀ θ : Γ, ∀ z ∈ ball (unitAnnulusPhysicalModel (e.1,θ,e.2)) η,
      UnitAnnulusPhysicalIsRoot Θ T h u b (e.1,θ,e.2) z → f θ=z.2.2)
    (hzero : unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A f)=0) :
    ∃ q : PhysicalAngularSlice Γ B, q.center=u ∧ q.label=b ∧ q.normal=f ∧
      q.IsNormalized A hsphere k Θ T h e.1 e.2 ∧
      ∀ θ, (q.horizontalRadius θ,q.horizontalAngle θ,q.normal θ) ∈
        ball (unitAnnulusPhysicalModel (e.1,θ,e.2)) η := by
  choose z hz hZ using hroot
  let q : PhysicalAngularSlice Γ B := ⟨u,b,fun θ => (z θ).1,fun θ => (z θ).2.1,f⟩
  have hzq (θ : Γ) : (q.horizontalRadius θ,q.horizontalAngle θ,q.normal θ) = z θ := by
    change ((z θ).1,(z θ).2.1,f θ)=z θ
    rw [hmatch θ _ (hz θ) (hZ θ)]
  refine ⟨q,rfl,rfl,rfl,⟨?_,hzero⟩,fun θ => hzq θ ▸ hz θ⟩
  intro θ
  exact ⟨unitAnnulusPhysicalRoot_radius_pos_of_mem_ball _ _ hη (hz θ),hzq θ ▸ hZ θ⟩

end

end Schauder.Analyticity
