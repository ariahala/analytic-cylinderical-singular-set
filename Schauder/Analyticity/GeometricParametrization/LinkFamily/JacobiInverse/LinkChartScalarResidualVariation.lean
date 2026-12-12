import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! # The linearized scalar-principal chart equation -/

namespace Schauder.Analyticity

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solving a curvature residual with two invertible changes of normal coordinates
leaves the scalar principal trace and a linear correction applied to curvature. -/
theorem eq_inverse_trace_forcing_add_curvature {L R : E →L[ℝ] E}
    (hL : IsUnit L) (hR : IsUnit R) {T F G : E}
    (h : R (L T - F) = G) :
    T = Ring.inverse L F + ((Ring.inverse L).comp (Ring.inverse R)) G := by
  have h₁ := congrArg (fun y : E => Ring.inverse R y) h
  change (Ring.inverse R * R) (L T - F) = (Ring.inverse R) G at h₁
  rw [Ring.inverse_mul_cancel _ hR, one_apply_eq_self] at h₁
  have h₂ := congrArg (fun y : E => Ring.inverse L y) (sub_eq_iff_eq_add.mp h₁)
  change (Ring.inverse L * L) T = (Ring.inverse L) ((Ring.inverse R) G + F) at h₂
  rw [Ring.inverse_mul_cancel _ hL, one_apply_eq_self, map_add, add_comm] at h₂
  exact h₂

/-- Differentiate the scalar-principal trace at a graph of zero curvature.
The coefficient variation multiplies the base Hessian. The datum is acted on
by the inverse changes of normal coordinates at the base graph. -/
theorem linearized_scalar_trace_of_curvature {ι : Type*} [Fintype ι]
    (a : ι → ℝ → ℝ) (H : ι → ℝ → E) (F G : ℝ → E) (B : ℝ → E →L[ℝ] E)
    {a' : ι → ℝ} {H' : ι → E} {F' G' : E} {B' : E →L[ℝ] E}
    (ha : ∀ i, HasDerivAt (a i) (a' i) 0) (hH : ∀ i, HasDerivAt (H i) (H' i) 0)
    (hF : HasDerivAt F F' 0) (hG : HasDerivAt G G' 0) (hB : HasDerivAt B B' 0)
    (hzero : G 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), (∑ i, a i t • H i t) = F t + B t (G t)) :
    (∑ i, a i 0 • H' i) + (∑ i, a' i • H i 0) = F' + B 0 G' := by
  have hleft : HasDerivAt (fun t => ∑ i, a i t • H i t)
      (∑ i, (a i 0 • H' i + a' i • H i 0)) 0 :=
    HasDerivAt.fun_sum fun i _ => (ha i).smul (hH i)
  have hright : HasDerivAt (fun t => F t + B t (G t)) (F' + B 0 G') 0 := by
    have h := hF.add (hB.clm_apply hG)
    change HasDerivAt (fun t => F t + B t (G t)) _ 0 at h
    simpa only [hzero, map_zero, zero_add, add_zero] using h
  have h := hleft.unique (hright.congr_of_eventuallyEq he)
  simpa only [Finset.sum_add_distrib] using h

private theorem hasDerivAt_affine_line {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (z dz : J) : HasDerivAt (fun t : ℝ => z + t • dz) dz 0 := by
  have h := (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const dz)
  change HasDerivAt (fun t : ℝ => z + t • dz) (0 + 1 • dz) 0 at h
  simpa only [zero_add, one_smul] using h

/-- On an affine height variation the differentiated coefficients consume
only the variation of the first jet. The curvature source is evaluated
using the change of normal coordinates at the base height. -/
theorem linearized_scalar_trace_of_firstJet {ι J : Type*} [Fintype ι]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    (a : ι → J → ℝ) (F : J → E) (B : J → E →L[ℝ] E)
    (z dz : J) (H dH : ι → E) (G : ℝ → E) {dG : E}
    (ha : ∀ i, DifferentiableAt ℝ (a i) z)
    (hF : DifferentiableAt ℝ F z) (hB : DifferentiableAt ℝ B z)
    (hG : HasDerivAt G dG 0) (hzero : G 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), (∑ i, a i (z + t • dz) • (H i + t • dH i)) =
      F (z + t • dz) + B (z + t • dz) (G t)) :
    (∑ i, a i z • dH i) + (∑ i, fderiv ℝ (a i) z dz • H i) = fderiv ℝ F z dz + B z dG := by
  let L (t : ℝ) := z + t • dz
  have hL : HasDerivAt L dz 0 := hasDerivAt_affine_line z dz
  have hL0 : L 0 = z := by simp [L]
  have hA (i : ι) : HasDerivAt (a i ∘ L) (fderiv ℝ (a i) z dz) 0 :=
    (show HasFDerivAt (a i) (fderiv ℝ (a i) z) (L 0) by rw [hL0]; exact (ha i).hasFDerivAt)
      |>.comp_hasDerivAt 0 hL
  have hFL : HasDerivAt (F ∘ L) (fderiv ℝ F z dz) 0 :=
    (show HasFDerivAt F (fderiv ℝ F z) (L 0) by rw [hL0]; exact hF.hasFDerivAt)
      |>.comp_hasDerivAt 0 hL
  have hBL : HasDerivAt (B ∘ L) (fderiv ℝ B z dz) 0 :=
    (show HasFDerivAt B (fderiv ℝ B z) (L 0) by rw [hL0]; exact hB.hasFDerivAt)
      |>.comp_hasDerivAt 0 hL
  have h := linearized_scalar_trace_of_curvature (fun i => a i ∘ L)
    (fun i t => H i + t • dH i) (F ∘ L) G (B ∘ L)
    hA (fun i => hasDerivAt_affine_line (H i) (dH i)) hFL hG hBL hzero he
  simpa only [Function.comp_apply, hL0, zero_smul, add_zero] using h

end Schauder.Analyticity
