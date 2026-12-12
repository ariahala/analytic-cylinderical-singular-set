import Schauder.Proposition44GeometricProof
import Schauder.Estimates.Superlinear.Spectral.SuperlinearHmSpectralPacking
import Schauder.Geometry.Sphere.Spectral.HmSpectralSobolev
import Schauder.Geometry.Sphere.Sobolev.HmSobolevRestrictionInjective

/-! Proposition 4.4 on the frozen minimal-link and harmonic-sphere models. -/

namespace Schauder

private theorem proposition_4_4_harmonicSphere_proved (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    proposition_4_4 k n hk hn .harmonicSphere := by
  intro α hα
  exact exists_superlinearEstimateAtExponent_hm_of_spectral_scale k n α hα
    (fun P => lowerHmSobolevCLM_injective P (show 4 ≤ 6 by decide))
    exists_uniform_hmSobolev_spectral_scale

/-- The round-sphere specialization of Proposition 4.4 with radial dimension one. -/
theorem proposition_4_4_harmonic_proved : proposition_4_4_harmonic := by
  intro n hn
  exact proposition_4_4_harmonicSphere_proved 1 n (by decide) hn

/-- Both manuscript cases of Proposition 4.4, including the weighted
estimates and spine traces. -/
theorem proposition_4_4_proved : proposition_4_4_geometric ∧ proposition_4_4_harmonic :=
  ⟨proposition_4_4_geometric_proved, proposition_4_4_harmonic_proved⟩

end Schauder
