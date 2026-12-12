import Schauder.Geometry.Sphere.LowModes.HmRotationChartJet
import Schauder.Geometry.Sphere.LowModes.HmRotationProjection

namespace Schauder

open scoped InnerProductSpace

/-- The tangent rotation with convention `v × θ` commutes with one covariant chart derivative. -/
theorem hmChartJet_one_rotate_tangent
    (x : Vec 2 → hmSphere) (u : hmSphere → Vec 3) (p : Vec 2)
    (hx : DifferentiableAt ℝ (fun q => (x q).val) p)
    (hu : DifferentiableAt ℝ (fun q => u (x q)) p)
    (htan : ∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0)
    (I : Fin 1 → Fin 2) :
    hmChartJet x (fun θ => hmRotationMode (u θ) θ) 1 p I =
      hmRotationMode (hmChartJet x u 1 p I) (x p) := by
  exact hmChartJet_one_rotation x u p I hx hu (htan (x p))

end Schauder
