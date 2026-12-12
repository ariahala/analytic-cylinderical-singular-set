module

public import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Decay for the exceptional Euler equation

In logarithmic radius the homogeneous exceptional equation has generator
`(u, v) ↦ (v, -c * u - k * v)`. Its entire forward evolution decays.
-/

public section

namespace Schauder

open Polynomial NormedSpace

/-- First-order generator of `u'' + k u' + c u = 0`. -/
@[expose] noncomputable def exceptionalEulerGenerator (k c : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-c) • ContinuousLinearMap.fst ℝ ℝ ℝ - k • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem exceptionalEulerGenerator_apply (k c : ℝ) (v : ℝ × ℝ) :
    exceptionalEulerGenerator k c v = (v.2, -c * v.1 - k * v.2) := rfl

private theorem exceptionalEulerGenerator_aeval (k c : ℝ) :
    aeval (exceptionalEulerGenerator k c) (X ^ 2 + C k * X + C c) = 0 := by
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · change (exceptionalEulerGenerator k c (exceptionalEulerGenerator k c v)).1 +
        k * (exceptionalEulerGenerator k c v).1 + c * v.1 = 0
    simp only [exceptionalEulerGenerator_apply]
    ring
  · change (exceptionalEulerGenerator k c (exceptionalEulerGenerator k c v)).2 +
        k * (exceptionalEulerGenerator k c v).2 + c * v.2 = 0
    simp only [exceptionalEulerGenerator_apply]
    ring

private theorem exceptionalEuler_root_re_neg {k c : ℝ} (hk : 0 < k) (hc : 0 < c)
    (z : ℂ) (hz : aeval z (X ^ 2 + C k * X + C c) = 0) : z.re < 0 := by
  have heq : z * z + (k : ℂ) * z + (c : ℂ) = 0 := by
    simpa only [map_add, map_mul, map_pow, aeval_X, aeval_C, pow_two,
      Complex.coe_algebraMap] using hz
  have hre : z.re * z.re - z.im * z.im + k * z.re + c = 0 := by
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] using congrArg Complex.re heq
  have him : (2 * z.re + k) * z.im = 0 := by
    have h := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] at h
    linear_combination h
  by_contra! hzre
  have hfactor : 0 < 2 * z.re + k := by linarith only [hzre, hk]
  have hzero := (mul_eq_zero.mp him).resolve_left hfactor.ne'
  rw [hzero, mul_zero, sub_zero] at hre
  nlinarith only [hre, sq_nonneg z.re, mul_nonneg hk.le hzre, hc]

/-- The homogeneous exceptional Euler evolution decays for all positive
`k` and `c`, including the repeated and nonreal characteristic roots. -/
theorem exceptionalEulerGenerator_exp_decay {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ t ≥ 0,
      ‖exp (t • exceptionalEulerGenerator k c)‖ ≤ K * Real.exp (-δ * t) :=
  (exceptionalEulerGenerator k c).exists_norm_exp_smul_le_of_aeval_eq_zero
    (exceptionalEulerGenerator_aeval k c) (fun z hz ↦ exceptionalEuler_root_re_neg hk hc z hz)

end Schauder
