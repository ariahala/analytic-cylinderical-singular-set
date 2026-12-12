import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersection

/-! Chart representations of physical roots of the slice intersection equation. -/

namespace Schauder.Analyticity

open Metric

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Express the horizontal angle in a chart and the normal component in the
fixed fiber at the chart center. -/
noncomputable def unitAnnulusEncodeIntersectionRoot
    (A : LinkAtlas l Γ) (i : Fin A.count) {p₀ p : Vec l}
    (L : sphericalNormalFiber Γ (A.param i p₀) ≃ₗᵢ[ℝ] sphericalNormalFiber Γ (A.param i p))
    (w : ℝ × Γ × Vec d) (hν : w.2.2 ∈ sphericalNormalFiber Γ (A.param i p)) :
    UnitAnnulusSliceUnknowns A i p₀ :=
  (w.1, (A.param i).symm w.2.1, L.symm ⟨w.2.2, hν⟩)

/-- Recover the horizontal angle and the normal component in the fiber of
the prescribed angle `p`. -/
noncomputable def unitAnnulusDecodeIntersectionRoot
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ p : Vec l)
    (z : UnitAnnulusSliceUnknowns A i p₀) : ℝ × Γ × Vec d :=
  (z.1, A.param i z.2.1, unitAnnulusBaseNormalCoordinates A i p₀ p z.2.2.val)

/-- Encoding and then decoding recovers a physical point whose horizontal
angle is in the chart target and whose normal component lies in the prescribed fiber. -/
theorem unitAnnulusDecodeIntersectionRoot_encode
    (A : LinkAtlas l Γ) (i : Fin A.count) {p₀ p : Vec l}
    (L : sphericalNormalFiber Γ (A.param i p₀) ≃ₗᵢ[ℝ] sphericalNormalFiber Γ (A.param i p))
    (hL : ∀ v, (L v).val = unitAnnulusBaseNormalCoordinates A i p₀ p v.val)
    (w : ℝ × Γ × Vec d) (hω : w.2.1 ∈ (A.param i).target)
    (hν : w.2.2 ∈ sphericalNormalFiber Γ (A.param i p)) :
    unitAnnulusDecodeIntersectionRoot A i p₀ p (unitAnnulusEncodeIntersectionRoot A i L w hν) = w := by
  refine Prod.ext rfl (Prod.ext ((A.param i).right_inv hω) ?_)
  change unitAnnulusBaseNormalCoordinates A i p₀ p (L.symm ⟨w.2.2, hν⟩).val = w.2.2
  rw [← hL (L.symm ⟨w.2.2, hν⟩), L.apply_symm_apply]

/-- The isometry makes the size of the normal component independent of the
choice of fixed normal coordinates. -/
theorem unitAnnulusEncodeIntersectionRoot_dist_model
    (A : LinkAtlas l Γ) (i : Fin A.count) {p₀ p : Vec l}
    (L : sphericalNormalFiber Γ (A.param i p₀) ≃ₗᵢ[ℝ] sphericalNormalFiber Γ (A.param i p))
    (w : ℝ × Γ × Vec d) (hν : w.2.2 ∈ sphericalNormalFiber Γ (A.param i p))
    (r₀ : ℝ) :
    dist (unitAnnulusEncodeIntersectionRoot A i L w hν) (r₀, p₀, 0) =
      max (dist w.1 r₀) (max (dist ((A.param i).symm w.2.1) p₀) ‖w.2.2‖) := by
  simp only [unitAnnulusEncodeIntersectionRoot, Prod.dist_eq, dist_zero_right, L.symm.norm_map]
  rfl

/-- Continuity of the forward chart controls the decoded angle near the
model unknown, uniformly in the radial center and the prescribed angle. -/
theorem exists_unitAnnulusDecodeIntersectionRoot_angle_dist_lt
    (A : LinkAtlas l Γ) (i : Fin A.count) {p₀ : Vec l} (hp₀ : p₀ ∈ (A.param i).source)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (r₀ : ℝ) (p : Vec l) (z : UnitAnnulusSliceUnknowns A i p₀),
      dist z (r₀, p₀, 0) < δ →
        dist (unitAnnulusDecodeIntersectionRoot A i p₀ p z).2.1 (A.param i p₀) < ε := by
  obtain ⟨δ, hδ, hchart⟩ := Metric.continuousAt_iff.mp ((A.param i).continuousAt hp₀) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro r₀ p z hz
  change dist (A.param i z.2.1) (A.param i p₀) < ε
  apply hchart
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hz
  exact hz.2.1

end Schauder.Analyticity
