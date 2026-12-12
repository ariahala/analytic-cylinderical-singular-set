import Schauder.Estimates.FixedDomain.Harmonic.HarmonicFixedDomainAssembly
import Schauder.Remark82Proof

/-! Proposition 6.9 of the manuscript. -/

namespace Schauder

/-- The fixed-domain weighted estimate and spine traces for the harmonic-map model. -/
theorem proposition_6_9_proved
    (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (hσ₀ : 0 < σ) (hσ₁ : σ < 1) :
    proposition_6_9 n hn σ hσ₀ hσ₁ :=
  proposition_6_9_of_remark_8_2 remark_8_2_proved n hn σ hσ₀ hσ₁

end Schauder
