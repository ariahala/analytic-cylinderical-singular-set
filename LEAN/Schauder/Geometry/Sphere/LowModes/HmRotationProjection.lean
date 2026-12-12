import Schauder.HarmonicMapFixedEstimate

namespace Schauder

theorem hmRotationMode_tangentProjection (θ : hmSphere) (c : Vec 3) :
    hmRotationMode (hmTangentProjection θ c) θ = hmRotationMode c θ := by
  ext i
  fin_cases i <;>
    simp [hmRotationMode, hmTangentProjection] <;> ring

end Schauder
