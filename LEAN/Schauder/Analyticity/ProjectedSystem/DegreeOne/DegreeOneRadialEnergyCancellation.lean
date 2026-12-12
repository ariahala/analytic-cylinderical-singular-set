import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # The degree-one radial energy cancellation -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a compactly supported variation in positive radius, the mixed term
in the derivative of `r b` cancels its full zeroth-order energy. -/
theorem degreeOne_radial_energy_cancellation {k : ℕ} (hk : 1 ≤ k) (b : ℝ → E)
    (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport b) (hs : tsupport b ⊆ Ioi 0) :
    (∫ r in Ioi (0 : ℝ), r^(k-1) * (‖b r + r • deriv b r‖^2 + ((k : ℝ)-1)*‖b r‖^2)) =
      ∫ r in Ioi (0 : ℝ), r^(k+1) * ‖deriv b r‖^2 := by
  let G (r : ℝ) := r^k * ⟪b r,b r⟫_ℝ
  let R (r : ℝ) := r^(k+1) * ‖deriv b r‖^2
  have hG : ContDiff ℝ 1 G := (contDiff_id.pow k).mul (hb.inner ℝ hb)
  have hcG : HasCompactSupport G :=
    hc.mono fun r hr hbr => hr (by simp [G, hbr])
  have hder (r : ℝ) : deriv G r =
      (k : ℝ)*r^(k-1)*‖b r‖^2 + r^k*(⟪b r,deriv b r⟫_ℝ + ⟪deriv b r,b r⟫_ℝ) := by
    have hd := (hb.differentiable one_ne_zero r).hasDerivAt
    have h := (hasDerivAt_pow k r).mul (hd.inner ℝ hd)
    simpa only [G, Pi.mul_def, real_inner_self_eq_norm_sq, mul_comm] using h.deriv
  have hzero : (∫ r in Ioi (0 : ℝ), deriv G r) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
      have hbr := image_eq_zero_of_notMem_tsupport (fun h => hr (hs h))
      simp [hder, hbr])]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hG hcG (1 : ℝ)
  have hcR : HasCompactSupport R :=
    hc.deriv.mono fun r hr hbr => hr (by simp [R, hbr])
  have hRcont : Continuous R := (continuous_id.pow (k+1)).mul (hb.continuous_deriv_one.norm.pow 2)
  have hpow (r : ℝ) : r^(k-1)*r = r^k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  calc
    _ = ∫ r in Ioi (0 : ℝ), deriv G r + R r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hsym : ⟪deriv b r,b r⟫_ℝ = ⟪b r,deriv b r⟫_ℝ := real_inner_comm _ _
      simp only [hder, hsym, norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
        abs_of_pos (mem_Ioi.mp hr), R, pow_succ r k, ← hpow]
      ring
    _ = _ := by
      rw [integral_add (hG.continuous_deriv_one.integrable_of_hasCompactSupport hcG.deriv).restrict
        (hRcont.integrable_of_hasCompactSupport hcR).restrict, hzero, zero_add]

end Schauder.Analyticity
