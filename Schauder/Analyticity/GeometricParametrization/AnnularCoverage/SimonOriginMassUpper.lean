import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonModelSphereMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryCenteredMassUpper

/-! # The initial model-cylinder mass bound at nearby centers -/

namespace Schauder.Analyticity

open MeasureTheory Metric

variable {d n N : ℕ} {Γ : Set (Vec d)} {M : VarifoldMeasure (d + n)}

/-- The tangent in the initial comparison bounds the normalized mass at every
sufficiently nearby center and every positive radius below the comparison scale. -/
theorem InitiallyClose.exists_uniform_normalizedBallMass_lt_modelCylinder
    {ε κ η : ℝ} (hClose : InitiallyClose N M Γ ε)
    (hM : IsMultiplicityOneStationary N M)
    (hΓ : IsCompact Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hκ : 0 ≤ κ) (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ p : Vec (d + n), ‖p‖ ≤ κ * R → ∀ r : ℝ, 0 < r → r ≤ R →
      r ^ (-(N : ℤ)) * (weight M).real (ball p r) <
        (1 + κ) ^ N * ((weight (surfaceVarifold N (modelCylinder Γ n))).real (ball 0 1) + η) := by
  have hTan : surfaceVarifold N (modelCylinder Γ n) ∈ tangents N M 0 := hClose.2.2.2
  obtain ⟨hFin, hSphere⟩ := modelCylinder_tangent_weight_locallyFinite_and_sphere_zero hΓ hsphere hTan
  let _ : IsLocallyFiniteMeasure (weight (surfaceVarifold N (modelCylinder Γ n))) := hFin
  exact hM.exists_uniform_normalizedBallMass_lt_tangent_unitBall hTan hSphere hκ hη

end Schauder.Analyticity
