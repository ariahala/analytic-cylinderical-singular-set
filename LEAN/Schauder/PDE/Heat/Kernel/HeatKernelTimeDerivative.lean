import Schauder.PDE.Heat.Kernel.HeatKernelScaling
import Schauder.PDE.Heat.Kernel.HeatKernel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Schauder

open Filter MeasureTheory Set
open scoped Topology

/-- The normalized heat kernel has the stated time derivative at every positive time. -/
theorem hasDerivAt_heatKernel_time {N : ℕ} {t : ℝ} (ht : 0 < t) (x : Vec N) :
    HasDerivAt (fun s : ℝ => heatKernel s x)
      ((‖x‖ ^ 2 / (4 * t ^ 2) - (Module.finrank ℝ (Vec N) : ℝ) / (2 * t)) *
        heatKernel t x) t := by
  let d : ℝ := Module.finrank ℝ (Vec N)
  let p : ℝ := -d / 2
  let c : ℝ := (∫ z : Vec N, heatGaussian z)⁻¹
  let q : ℝ := ‖x‖ ^ 2
  let g (s : ℝ) : ℝ := -q / (4 * s)
  let f (s : ℝ) : ℝ := c * s ^ p * Real.exp (g s)
  have hunit (y : Vec N) : heatKernel 1 y = c * heatGaussian y := by
    simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul, c]
  have hprofile (s : ℝ) (hs : 0 < s) : heatKernel s x = f s := by
    have hpow : ((Real.sqrt s) ^ Module.finrank ℝ (Vec N))⁻¹ = s ^ p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
        ← Real.rpow_neg hs.le]
      congr 1
      dsimp only [p, d]
      ring
    rw [heatKernel_eq_inv_sqrt_pow_mul_unit hs x, hpow, hunit,
      heatGaussian_inv_sqrt_smul hs]
    change s ^ p * (c * Real.exp (g s)) = c * s ^ p * Real.exp (g s)
    ring
  have hrpow : HasDerivAt (fun s : ℝ => s ^ p) ((p / t) * t ^ p) t := by
    have hfactor : p * t ^ (p - 1) = (p / t) * t ^ p := by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg ht.le, Real.rpow_one]
      ring
    rw [← hfactor]
    exact Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hdenom : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (4 : ℝ)
  have hg : HasDerivAt g (q / (4 * t ^ 2)) t := by
    have hne : (4 : ℝ) * t ≠ 0 := mul_ne_zero (by norm_num) ht.ne'
    convert (hasDerivAt_const t (-q)).div hdenom hne using 1
    field_simp [ht.ne'] <;> ring
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (g s))
      ((q / (4 * t ^ 2)) * Real.exp (g t)) t := by
    simpa only [mul_comm] using hg.exp
  have hf : HasDerivAt f ((q / (4 * t ^ 2) + p / t) * f t) t := by
    convert (hrpow.const_mul c).mul hexp using 1
    dsimp only [f]
    ring
  have hcoeff : q / (4 * t ^ 2) + p / t =
      ‖x‖ ^ 2 / (4 * t ^ 2) - (Module.finrank ℝ (Vec N) : ℝ) / (2 * t) := by
    dsimp only [q, p, d]
    ring
  have hevent : (fun s : ℝ => heatKernel s x) =ᶠ[𝓝 t] f := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hprofile s hs
  rw [← hcoeff, hprofile t ht]
  exact hf.congr_of_eventuallyEq hevent

end Schauder
