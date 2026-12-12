import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSlicePhysicalSimilarity
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalTangentDifference
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonHorizontalStraighteningAnalytic

/-! # The homogeneous normalized slice of a tilted tangent cylinder -/

namespace Schauder.Analyticity

open Set

variable {l d n : ℕ} {Γ : Set (Vec d)} {B : Type*}

noncomputable section

/-- Data for a horizontal section at one fixed radius and axial point. The
radius and angle on the horizontal graph record the point correspondence. -/
structure PhysicalAngularSlice (Γ : Set (Vec d)) (B : Type*) where
  center : Vec d
  label : B
  horizontalRadius : Γ → ℝ
  horizontalAngle : Γ → Γ
  normal : C(Γ,Vec d)

/-- The slice satisfies the physical intersection at each angular point, and
its continuous normal displacement annihilates both defining moments. -/
def PhysicalAngularSlice.IsNormalized [CompactSpace Γ] (q : PhysicalAngularSlice Γ B)
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (r : ℝ) (y : Vec n) : Prop :=
  (∀ θ, 0 < q.horizontalRadius θ ∧ UnitAnnulusPhysicalIsRoot Θ T u q.center q.label
    (r,θ,y) (q.horizontalRadius θ,q.horizontalAngle θ,q.normal θ)) ∧
    unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A q.normal) = 0

/-- Transport a section by a transverse translation and change of length scale. -/
def PhysicalAngularSlice.similarity (q : PhysicalAngularSlice Γ B) (a₀ : Vec d) (ρ : ℝ) :
    PhysicalAngularSlice Γ B where
  center := a₀+ρ•q.center
  label := q.label
  horizontalRadius θ := ρ*q.horizontalRadius θ
  horizontalAngle := q.horizontalAngle
  normal := ρ • q.normal

theorem PhysicalAngularSlice.isNormalized_similarity_iff [CompactSpace Γ]
    (q : PhysicalAngularSlice Γ B) (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (a₀ : Vec d) (y₀ : Vec n) {ρ : ℝ} (hρ : 0 < ρ)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (r : ℝ) (y : Vec n) :
    (q.similarity a₀ ρ).IsNormalized A hsphere k Θ T u (ρ*r) (y₀+ρ•y) ↔
      q.IsNormalized A hsphere k Θ T (unitAnnulusSimilarityHeight a₀ y₀ ρ u) r y := by
  unfold IsNormalized
  apply and_congr _ (unitAnnulusGaugeMoments_similarity_zero_iff A hsphere k hρ.ne' q.normal)
  apply forall_congr'
  intro θ
  exact and_congr (mul_pos_iff_of_pos_left hρ)
    (unitAnnulusPhysicalIsRoot_similarity_iff Θ T a₀ y₀ hρ.ne' u q.center q.label
      (r,θ,y) (q.horizontalRadius θ,q.horizontalAngle θ,q.normal θ))

/-- Recentering along the tilted spine and dilating preserves the very same
horizontal height of the tangent cylinder. -/
theorem tangentHorizontalHeight_similarity (L : Vec n →L[ℝ] Vec d) (Q : Γ → Vec d)
    (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0) :
    unitAnnulusSimilarityHeight (L y₀) y₀ ρ (tangentHorizontalHeight L Q) =
      tangentHorizontalHeight L Q := by
  funext x
  simp only [unitAnnulusSimilarityHeight,unitAnnulusSimilarityBase,tangentHorizontalHeight,
    tangentHorizontalGraph,map_add,map_smul,← smul_smul]
  rw [show L y₀ + ρ • L x.2.2 + ρ • (x.1 • tangentHorizontalLinearMap L (Q x.2.1)) -
        ρ • (x.1 • x.2.1.val) - L y₀ =
      ρ • (L x.2.2 + (x.1 • tangentHorizontalLinearMap L (Q x.2.1)) - x.1 • x.2.1.val) by
    rw [smul_sub,smul_add]
    abel, smul_smul,inv_mul_cancel₀ hρ,one_smul]

/-- If the unit section is normalized at `(1,0)`, then at `(r,y)` the center
is `L y + r • q.center`, the label is `q.label`, and the normal field is
`r • q.normal`. All three refer to a solution of the two actual moment equations. -/
theorem PhysicalAngularSlice.isNormalized_tangentCylinder [CompactSpace Γ]
    (q : PhysicalAngularSlice Γ B) (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (L : Vec n →L[ℝ] Vec d) (Q : Γ → Vec d)
    (hq : q.IsNormalized A hsphere k Θ T (tangentHorizontalHeight L Q) 1 0)
    {r : ℝ} (hr : 0 < r) (y : Vec n) :
    (q.similarity (L y) r).IsNormalized A hsphere k Θ T (tangentHorizontalHeight L Q) r y := by
  have h := q.isNormalized_similarity_iff A hsphere k Θ T (L y) y hr (tangentHorizontalHeight L Q)
    1 (0 : Vec n)
  simpa only [mul_one,smul_zero,add_zero,tangentHorizontalHeight_similarity L Q y hr.ne'] using
    h.mpr (by simpa only [tangentHorizontalHeight_similarity L Q y hr.ne'] using hq)

/-- Uniqueness of the unit normalized section identifies all three coordinates
of the slice of the tilted cylinder on the corresponding transported domain. -/
theorem existsUnique_normalized_tangentCylinder_similarity [CompactSpace Γ]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (L : Vec n →L[ℝ] Vec d) (Q : Γ → Vec d) (V : Set (PhysicalAngularSlice Γ B))
    (hunit : ∃! q, q ∈ V ∧ q.IsNormalized A hsphere k Θ T (tangentHorizontalHeight L Q) 1 0)
    {r : ℝ} (hr : 0 < r) (y : Vec n) :
    ∃! q, q ∈ (fun q : PhysicalAngularSlice Γ B => q.similarity (L y) r) '' V ∧
      q.IsNormalized A hsphere k Θ T (tangentHorizontalHeight L Q) r y := by
  obtain ⟨q,⟨hqV,hq⟩,huniq⟩ := hunit
  refine ⟨_,⟨⟨q,hqV,rfl⟩,q.isNormalized_tangentCylinder A hsphere k Θ T L Q hq hr y⟩,?_⟩
  rintro _ ⟨⟨q',hq'V,rfl⟩,hs⟩
  have h := q'.isNormalized_similarity_iff A hsphere k Θ T (L y) y hr (tangentHorizontalHeight L Q)
    1 (0 : Vec n)
  simp only [mul_one,smul_zero,add_zero,tangentHorizontalHeight_similarity L Q y hr.ne'] at h
  exact congrArg (fun v : PhysicalAngularSlice Γ B => v.similarity (L y) r) (huniq q' ⟨hq'V,h.mp hs⟩)

/-- On an untilted cylinder the center and normal field vanish and the label is
the original link parameter. -/
def untiltedCylinderSlice (b : B) : PhysicalAngularSlice Γ B where
  center := 0
  label := b
  horizontalRadius := fun _ => 1
  horizontalAngle := id
  normal := 0

theorem isNormalized_untiltedCylinderSlice [CompactSpace Γ]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d) (b : B) :
    (untiltedCylinderSlice b).IsNormalized A hsphere k Θ T
      (tangentHorizontalHeight (0 : Vec n →L[ℝ] Vec d) (fun θ => Θ (b,θ))) 1 0 := by
  refine ⟨fun θ => ⟨zero_lt_one, (sphericalNormalFiber Γ θ).zero_mem,?_⟩,?_⟩
  · have hlin (v : Vec d) : tangentHorizontalLinearMap (0 : Vec n →L[ℝ] Vec d) v = v := by
      simpa only [horizontalStraighteningMap_zero, LinearMap.id_apply] using
        horizontalStraighteningMap_tangentHorizontalLinearMap (0 : Vec n →L[ℝ] Vec d) v
    simp [untiltedCylinderSlice,unitAnnulusPhysicalIntersectionResidual,tangentHorizontalHeight,
      tangentHorizontalGraph,hlin]
  · simp [untiltedCylinderSlice]

end

end Schauder.Analyticity
