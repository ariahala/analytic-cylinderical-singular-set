import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonOriginMassUpper
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessRotation

/-! # The uniform origin mass budget of the normalized Simon data -/

namespace Schauder.Analyticity

open Set Metric MeasureTheory

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d + n)}
  {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ}

/-- At the origin, the normalized height and tilt recover the fixed model cylinder. -/
theorem SimonData.modelCylinder_mem_tangents_zero (h : SimonData chart M Φ b σ τ C ε bounds)
    (hτ : 0 < τ) (hsphere : ∀ a : Γ, ‖a.val‖ = 1) :
    surfaceVarifold (k + n) (modelCylinder Γ n) ∈ tangents (k + n) M 0 := by
  have hLabel : b 0 = ⟨0, chart.zero_mem⟩ := Subtype.ext h.link_zero
  have hDirection : linkDirection (0 : NormalSection Γ) = Subtype.val := by
    funext a
    simp [linkDirection, hsphere a]
  have hRange : range ((↑) : Γ → Vec d) = Γ := by
    ext x
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hRotation : spineRotation (0 : Vec n →L[ℝ] Vec d) = id := by
    funext p
    rw [← spineRotationCLM_apply, spineRotationCLM_zero]
    rfl
  have hCylinder : cylinderAt chart Φ b 0 = modelCylinder Γ n := by
    simp only [cylinderAt, hLabel, h.tilt_zero, centeredCylinder, chart.height_zero, hRotation,
      image_id, deformedCone, hDirection, hRange, modelCylinder]
  have hCenter : (splitCoords d n).symm (Φ 0, (0 : Vec n)) = 0 := by
    rw [h.graph_zero]
    change (splitCoords d n).symm (0 : Vec d × Vec n) = 0
    exact map_zero _
  have hTangents := h.tangent_unique 0 (mem_ball_self (by positivity))
  rw [hCenter, hCylinder] at hTangents
  rw [hTangents]
  exact mem_singleton _

/-- The origin tangent bounds normalized mass uniformly for nearby centers
and all smaller scales. The resulting cutoff may depend on the surface. -/
theorem SimonData.exists_uniform_normalizedBallMass_lt_modelCylinder
    (h : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    (hτ : 0 < τ) (hsphere : ∀ a : Γ, ‖a.val‖ = 1) {κ η : ℝ} (hκ : 0 ≤ κ) (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ p : Vec (d + n), ‖p‖ ≤ κ * R → ∀ r : ℝ, 0 < r → r ≤ R →
      r ^ (-((k + n : ℕ) : ℤ)) * (weight M).real (ball p r) <
        (1 + κ) ^ (k + n) * ((weight (surfaceVarifold (k + n) (modelCylinder Γ n))).real (ball 0 1) + η) := by
  have hTan := h.modelCylinder_mem_tangents_zero hτ hsphere
  obtain ⟨hFin, hSphere⟩ := modelCylinder_tangent_weight_locallyFinite_and_sphere_zero
    A.compact_link hsphere hTan
  let _ : IsLocallyFiniteMeasure (weight (surfaceVarifold (k + n) (modelCylinder Γ n))) := hFin
  exact hM.exists_uniform_normalizedBallMass_lt_tangent_unitBall hTan hSphere hκ hη

end Schauder.Analyticity
