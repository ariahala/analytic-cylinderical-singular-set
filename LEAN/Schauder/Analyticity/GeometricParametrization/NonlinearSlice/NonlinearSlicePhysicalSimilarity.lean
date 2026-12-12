import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionOverlap
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalGeometry
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeMoments
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeContinuousJet

/-! # Translation and dilation of the physical slice equations -/

namespace Schauder.Analyticity

open Set

variable {l d n : ℕ} {Γ : Set (Vec d)} {B : Type*}

noncomputable section

/-- Return from rescaled polar and axial coordinates to the original base. -/
def unitAnnulusSimilarityBase (y₀ : Vec n) (ρ : ℝ) (x : UnitAnnulusPhysicalBase Γ n) :
    UnitAnnulusPhysicalBase Γ n := (ρ*x.1,x.2.1,y₀+ρ • x.2.2)

/-- Recenter the physical transverse perturbation about `a₀` and dilate its graph. -/
def unitAnnulusSimilarityHeight (a₀ : Vec d) (y₀ : Vec n) (ρ : ℝ)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (x : UnitAnnulusPhysicalBase Γ n) : Vec d :=
  ρ⁻¹ • (u (unitAnnulusSimilarityBase y₀ ρ x)-a₀)

/-- Return the radius and normal displacement of an intersection to physical units.
The horizontal angle is preserved. -/
def unitAnnulusSimilarityRoot (ρ : ℝ) (z : UnitAnnulusPhysicalRoot Γ) :
    UnitAnnulusPhysicalRoot Γ := (ρ*z.1,z.2.1,ρ • z.2.2)

theorem unitAnnulusSimilarityRoot_inv {ρ : ℝ} (hρ : ρ ≠ 0) (z : UnitAnnulusPhysicalRoot Γ) :
    unitAnnulusSimilarityRoot ρ⁻¹ (unitAnnulusSimilarityRoot ρ z) = z := by
  rcases z with ⟨r,θ,v⟩
  simp [unitAnnulusSimilarityRoot,smul_smul,← mul_assoc,hρ]

/-- The graph given by the rescaled height maps exactly onto the original
horizontal graph with its physical axial coordinate. -/
theorem unitAnnulusHorizontalGraph_similarity (a₀ : Vec d) (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (x : UnitAnnulusPhysicalBase Γ n) :
    (a₀,y₀) + ρ • unitAnnulusHorizontalGraph (unitAnnulusSimilarityHeight a₀ y₀ ρ u) x =
      unitAnnulusHorizontalGraph u (unitAnnulusSimilarityBase y₀ ρ x) := by
  apply Prod.ext
  · change a₀ + ρ • (x.1 • x.2.1.val + ρ⁻¹ • (u _ - a₀)) = (ρ*x.1) • x.2.1.val + u _
    rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ hρ,one_smul]
    abel
  · rfl

/-- The intersection residual has weight one under recentering and positive
dilation. This equality holds for every trial and every proposed root. -/
theorem unitAnnulusPhysicalIntersectionResidual_similarity
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (a₀ : Vec d) (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (a : Vec d) (b : B)
    (x : UnitAnnulusPhysicalBase Γ n) (z : UnitAnnulusPhysicalRoot Γ) :
    unitAnnulusPhysicalIntersectionResidual Θ T u (a₀+ρ•a) b
        (unitAnnulusSimilarityBase y₀ ρ x) (unitAnnulusSimilarityRoot ρ z) =
      ρ • unitAnnulusPhysicalIntersectionResidual Θ T (unitAnnulusSimilarityHeight a₀ y₀ ρ u)
        a b x z := by
  simp only [unitAnnulusPhysicalIntersectionResidual,unitAnnulusSimilarityRoot,
    unitAnnulusSimilarityHeight,unitAnnulusSimilarityBase,smul_sub,smul_add,smul_smul,
    mul_inv_cancel₀ hρ,one_smul,map_smul]
  abel

/-- A rescaled root is admissible exactly when its physical representative is.
This includes membership in the reference normal fiber at the prescribed angle. -/
theorem unitAnnulusPhysicalIsRoot_similarity_iff
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (a₀ : Vec d) (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (a : Vec d) (b : B)
    (x : UnitAnnulusPhysicalBase Γ n) (z : UnitAnnulusPhysicalRoot Γ) :
    UnitAnnulusPhysicalIsRoot Θ T u (a₀+ρ•a) b (unitAnnulusSimilarityBase y₀ ρ x)
        (unitAnnulusSimilarityRoot ρ z) ↔
      UnitAnnulusPhysicalIsRoot Θ T (unitAnnulusSimilarityHeight a₀ y₀ ρ u) a b x z := by
  unfold UnitAnnulusPhysicalIsRoot
  rw [unitAnnulusPhysicalIntersectionResidual_similarity _ _ _ _ hρ]
  change (ρ • z.2.2 ∈ sphericalNormalFiber Γ x.2.1 ∧ ρ • _ = 0) ↔ _
  rw [Submodule.smul_mem_iff _ hρ,smul_eq_zero_iff_right hρ]

/-- A unique root on a given set of small candidate roots transports to the
image of exactly that set. This applies to open neighborhoods with any relative
angular and radial sizes. -/
theorem existsUnique_unitAnnulusPhysicalIsRoot_similarity
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (a₀ : Vec d) (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (a : Vec d) (b : B)
    (x : UnitAnnulusPhysicalBase Γ n) (V : Set (UnitAnnulusPhysicalRoot Γ))
    (h : ∃! z, z ∈ V ∧ UnitAnnulusPhysicalIsRoot Θ T (unitAnnulusSimilarityHeight a₀ y₀ ρ u)
      a b x z) :
    ∃! w, w ∈ unitAnnulusSimilarityRoot ρ '' V ∧ UnitAnnulusPhysicalIsRoot Θ T u
      (a₀+ρ•a) b (unitAnnulusSimilarityBase y₀ ρ x) w := by
  obtain ⟨z,⟨hz,hr⟩,huniq⟩ := h
  have hiff := unitAnnulusPhysicalIsRoot_similarity_iff Θ T a₀ y₀ hρ u a b x
  refine ⟨_,⟨⟨z,hz,rfl⟩,(hiff z).2 hr⟩,?_⟩
  rintro _ ⟨⟨z',hz',rfl⟩,hr'⟩
  exact congrArg _ (huniq z' ⟨hz',(hiff z').1 hr'⟩)

/-- The two gauge moments of the decoded physical normal displacement transform
with the same factor as that displacement, so their simultaneous zero is intrinsic. -/
theorem unitAnnulusGaugeMoments_similarity_zero_iff [CompactSpace Γ]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    {ρ : ℝ} (hρ : ρ ≠ 0) (v : C(Γ,Vec d)) :
    unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (ρ • v)) = 0 ↔
      unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A v) = 0 := by
  rw [map_smul,map_smul,smul_eq_zero_iff_right hρ]

end

end Schauder.Analyticity
