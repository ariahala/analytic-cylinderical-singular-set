import Schauder.Geometry.Sphere.Jets.HmCompactAllOrderJetComparison
import Schauder.Geometry.Sphere.Sobolev.HmSmoothSobolevRealization

/-! Completed jets of chartwise smooth tangent sections of the sphere. -/

namespace Schauder

/-- The order-`s` completed geometric jet of a smooth tangent section. -/
noncomputable abbrev smoothHmTangentSectionJet (A : LinkAtlas 2 hmSphere) (s : ℕ)
    (u : SmoothHmTangentSection A) : ↥(hmTangentSobolevSubspace A s) :=
  smoothHmTangentSobolev A u.val u.property.1 u.property.2 s

end Schauder
