import Schauder.Basic

namespace Schauder

open Filter
open scoped Topology

/-- The first derivative and radial translation operator of a logarithmic cutoff. -/
theorem radialLogCutoff_translation_derivatives
    (k : ℕ) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ)
    (L r : ℝ) (hL : 0 < L) (hr : 0 < r) :
    let η : ℝ → ℝ := fun s => χ (2 + Real.log s / L)
    let q : ℝ := 2 + Real.log r / L
    deriv η r = deriv χ q / (L * r) ∧
      deriv (deriv η) r + ((k : ℝ) - 1) / r * deriv η r =
        (((k : ℝ) - 2) * deriv χ q / L + deriv (deriv χ) q / L ^ 2) / r ^ 2 := by
  intro η q
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hinner (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun x : ℝ => 2 + Real.log x / L) (s⁻¹ / L) s := by
    exact ((Real.hasDerivAt_log (ne_of_gt hs)).div_const L).const_add 2
  have hχdiff : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hfirst (s : ℝ) (hs : 0 < s) :
      deriv η s = deriv χ (2 + Real.log s / L) / (L * s) := by
    have houter :
        HasDerivAt χ (deriv χ (2 + Real.log s / L)) (2 + Real.log s / L) :=
      (hχdiff (2 + Real.log s / L)).hasDerivAt
    have hchain :
        HasDerivAt (fun x : ℝ => χ (2 + Real.log x / L))
          (deriv χ (2 + Real.log s / L) * (s⁻¹ / L)) s :=
      houter.comp s (hinner s hs)
    change deriv (fun x : ℝ => χ (2 + Real.log x / L)) s =
      deriv χ (2 + Real.log s / L) / (L * s)
    rw [hchain.deriv]
    field_simp [hL0, ne_of_gt hs] <;> ring
  have hχderiv : ContDiff ℝ 1 (deriv χ) := by
    first
    | exact hχ.deriv' (by norm_num)
    | exact hχ.deriv (by norm_num)
    | exact hχ.deriv'
    | exact hχ.deriv
  have hχderivDiff : Differentiable ℝ (deriv χ) :=
    hχderiv.differentiable (by norm_num)
  have hnum :
      HasDerivAt (fun s : ℝ => deriv χ (2 + Real.log s / L))
        (deriv (deriv χ) q * (r⁻¹ / L)) r := by
    have houter : HasDerivAt (deriv χ) (deriv (deriv χ) q) q :=
      (hχderivDiff q).hasDerivAt
    exact houter.comp r (hinner r hr)
  have hden : HasDerivAt (fun s : ℝ => L * s) L r := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul L
  have hquot :
      HasDerivAt (fun s : ℝ => deriv χ (2 + Real.log s / L) / (L * s))
        ((deriv (deriv χ) q * (r⁻¹ / L) * (L * r) - deriv χ q * L) /
          (L * r) ^ 2) r :=
    hnum.div hden (mul_ne_zero hL0 hr0)
  have hlocal :
      deriv η =ᶠ[𝓝 r] (fun s : ℝ => deriv χ (2 + Real.log s / L) / (L * s)) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact hfirst s hs
  have hsecond :
      HasDerivAt (deriv η)
        ((deriv (deriv χ) q * (r⁻¹ / L) * (L * r) - deriv χ q * L) /
          (L * r) ^ 2) r := by
    first
    | exact hquot.congr_of_eventuallyEq hlocal
    | exact hquot.congr_of_eventuallyEq hlocal.symm
  refine ⟨hfirst r hr, ?_⟩
  have hrfirst : deriv η r = deriv χ q / (L * r) := hfirst r hr
  rw [hsecond.deriv, hrfirst]
  field_simp [hL0, hr0] <;> ring

end Schauder
