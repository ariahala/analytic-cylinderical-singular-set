import Schauder.Estimates.Translation.Trace.TraceLiftingIdentities

namespace Schauder

open scoped BigOperators

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weighted second derivative of the trace lifting uses the first and
second weighted jets of the mollification. -/
theorem smul_dirDeriv_dirDeriv_traceLift
    (k : ℕ) (S : Point n → E) (p a b : Point n) (hS : ContDiffAt ℝ 2 S p) :
    p.1 • dirDeriv a (dirDeriv b (traceLift k S)) p =
      ((k : ℝ) - 1)⁻¹ •
        (b.1 • (p.1 • dirDeriv a S p) + a.1 • (p.1 • dirDeriv b S p) +
          p.1 ^ 2 • dirDeriv a (dirDeriv b S) p) := by
  rw [dirDeriv_traceLift_twice k S p a b hS, smul_comm p.1 (((k : ℝ) - 1)⁻¹)]
  simpa only [smul_add, smul_comm p.1 b.1, smul_comm p.1 a.1,
    smul_smul p.1 p.1, pow_two, add_assoc]

/-- The forcing of the lifting uses the same weighted derivative jets. -/
theorem smul_translationOp_traceLift_of_weightedJets
    (k : ℕ) (S : Point n → E) (p : Point n) (hk : 2 ≤ k) (hp : 0 < p.1)
    (hS : ContDiffAt ℝ 2 S p) :
    let J₁ := p.1 • dirDeriv (radialDir n) S p
    let J₂ (v : Point n) := p.1 ^ 2 • dirDeriv v (dirDeriv v S) p
    p.1 • translationOp k (traceLift k S) p =
      S p + ((k : ℝ) - 1)⁻¹ •
        (((k : ℝ) + 1) • J₁ + (J₂ (radialDir n) + ∑ i : Fin n, J₂ (tangentDir i))) := by
  intro J₁ J₂
  rw [traceLift_translationOp k S p hk hp hS]
  simp only [J₁, J₂, smul_smul, smul_add, Finset.smul_sum]

end Schauder
