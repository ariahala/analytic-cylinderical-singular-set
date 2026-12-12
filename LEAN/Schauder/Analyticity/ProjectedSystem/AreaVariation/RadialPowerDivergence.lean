import Schauder.Basic

/-! # Expansion of the divergence of a radial power times a base current -/

namespace Schauder.Analyticity

variable {n : ℕ}

/-- Multiplying by the radius before expanding avoids negative powers for the
constant weight. The identity holds even at the origin. -/
theorem radial_mul_divergence_pow (m : ℕ) (G : Fin (n+1) → Point n → ℝ) (p : Point n)
    (hG : ∀ j, DifferentiableAt ℝ (G j) p) :
    p.1 * (∑ j, dirDeriv (coordDir n j) (fun q => q.1 ^ m * G j q) p) =
      p.1 ^ m * ((m : ℝ) * G 0 p + p.1 * ∑ j, dirDeriv (coordDir n j) (G j) p) := by
  have hD (j : Fin (n+1)) :
      dirDeriv (coordDir n j) (fun q => q.1 ^ m * G j q) p =
        p.1 ^ m * dirDeriv (coordDir n j) (G j) p +
          ((m : ℝ) * p.1 ^ (m-1)) * ((coordDir n j).1 * G j p) := by
    have hd := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow m).mul (hG j).hasFDerivAt).fderiv
    simp only [dirDeriv]
    rw [show fderiv ℝ (fun q : Point n => q.1 ^ m * G j q) p = _ from hd]
    simp only [add_apply, smul_apply, nsmul_eq_mul, smul_eq_mul,
      show (ContinuousLinearMap.fst ℝ ℝ (Vec n)) (coordDir n j) = (coordDir n j).1 from rfl]
    ring
  have hcoord : ∑ j, (coordDir n j).1 * G j p = G 0 p := by
    rw [Fin.sum_univ_succ]
    simp [coordDir, radialDir, tangentDir]
  simp_rw [hD]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcoord]
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

end Schauder.Analyticity
