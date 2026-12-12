module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A strip bound for the first derivative in the forced exceptional Euler equation. -/

public section

namespace Schauder

open Set

/-- The scalar first derivative is bounded in terms of the solution and forcing on the preceding
unit interval. This estimate needs no limit at the infinite endpoint. -/
theorem norm_derivative_le_of_damped_equation {k t B F : ℝ} (hk : 0 ≤ k)
    (hF : 0 ≤ F) {u v g : ℝ → ℝ}
    (hu : ∀ s ∈ Icc (t - 1) t, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ Icc (t - 1) t, HasDerivAt v (-k * v s + g s) s)
    (huB : ∀ s ∈ Icc (t - 1) t, ‖u s‖ ≤ B)
    (hgF : ∀ s ∈ Icc (t - 1) t, ‖g s‖ ≤ F) : ‖v t‖ ≤ 2 * B + F := by
  have hlt : t - 1 < t := by linarith
  have hcont : ContinuousOn u (Icc (t - 1) t) := fun s hs ↦
    (hu s hs).continuousAt.continuousWithinAt
  obtain ⟨s, hs, heq⟩ := exists_deriv_eq_slope u hlt hcont
    (fun s hs ↦ (hu s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
  rw [(hu s (Ioo_subset_Icc_self hs)).deriv, show t - (t - 1) = 1 by ring, div_one] at heq
  have hsmall : ‖v s‖ ≤ 2 * B := by
    rw [heq, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (huB t ⟨hlt.le, le_rfl⟩) (huB (t - 1) ⟨le_rfl, hlt.le⟩))
  let z : ℝ → ℝ := fun r ↦ Real.exp (k * (r - t)) * v r
  have hexp (r : ℝ) : HasDerivAt (fun r ↦ Real.exp (k * (r - t)))
      (Real.exp (k * (r - t)) * k) r := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id r).sub_const t).const_mul k).exp
  have hz (r : ℝ) (hr : r ∈ Icc s t) :
      HasDerivWithinAt z (Real.exp (k * (r - t)) * g r) (Icc s t) r := by
    refine (((hexp r).mul (hv r ⟨hs.1.le.trans hr.1, hr.2⟩)).congr_deriv ?_).hasDerivWithinAt
    ring
  have he (r : ℝ) (hrt : r ≤ t) : Real.exp (k * (r - t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hrt))
  have hdiff : ‖z t - z s‖ ≤ F * ‖t - s‖ :=
    (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hz
      (fun r hr ↦ by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        simpa only [one_mul] using mul_le_mul (he r hr.2)
          (hgF r ⟨hs.1.le.trans hr.1, hr.2⟩) (norm_nonneg _) zero_le_one)
      ⟨le_rfl, hs.2.le⟩ ⟨hs.2.le, le_rfl⟩
  have hdiff' : ‖v t - z s‖ ≤ F := by
    have hdist : ‖t - s‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le)]
      linarith only [hs.1]
    have h := hdiff.trans (mul_le_mul_of_nonneg_left hdist hF)
    simpa only [z, sub_self, mul_zero, Real.exp_zero, one_mul, mul_one] using h
  have hzs : ‖z s‖ ≤ 2 * B := by
    rw [show z s = Real.exp (k * (s - t)) * v s from rfl, norm_mul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    simpa only [one_mul] using mul_le_mul (he s hs.2.le) hsmall (norm_nonneg _) zero_le_one
  calc
    ‖v t‖ = ‖(v t - z s) + z s‖ := by rw [sub_add_cancel]
    _ ≤ ‖v t - z s‖ + ‖z s‖ := norm_add_le _ _
    _ ≤ 2 * B + F := by simpa only [add_comm F] using add_le_add hdiff' hzs

end Schauder
