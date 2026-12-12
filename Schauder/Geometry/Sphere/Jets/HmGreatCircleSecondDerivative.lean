import Schauder.HarmonicMapFixedEstimate
import TauCeti.Analysis.Calculus.SecondDerivative

namespace Schauder

open scoped InnerProductSpace

/-- A rational parametrization of a great circle has the unit-speed second jet at zero. -/
theorem hmGreatCircle_deriv_deriv (θ : hmSphere) (v : Vec 3)
    (hv : ‖v‖ = 1) (htan : ⟪v, θ.val⟫_ℝ = 0)
    (F : Vec 3 → ℝ) (hF : ContDiff ℝ 2 F) :
    let c := fun t : ℝ =>
      ((1 - t ^ 2 / 4) / (1 + t ^ 2 / 4)) • θ.val +
        (t / (1 + t ^ 2 / 4)) • v
    (∀ t : ℝ, c t ∈ hmSphere) ∧
      deriv (deriv (F ∘ c)) 0 =
        fderiv ℝ (fderiv ℝ F) θ.val v v - fderiv ℝ F θ.val θ.val := by
  let d : ℝ → ℝ := fun t => 1 + t ^ 2 / 4
  let m : ℝ → ℝ := fun t => 1 - t ^ 2 / 4
  let a : ℝ → ℝ := fun t => m t / d t
  let b : ℝ → ℝ := fun t => t / d t
  let c : ℝ → Vec 3 := fun t => a t • θ.val + b t • v
  change (∀ t : ℝ, c t ∈ hmSphere) ∧
    deriv (deriv (F ∘ c)) 0 =
      fderiv ℝ (fderiv ℝ F) θ.val v v - fderiv ℝ F θ.val θ.val
  have hd_pos (t : ℝ) : 0 < d t := by
    dsimp [d]
    positivity
  have hd_ne (t : ℝ) : d t ≠ 0 := ne_of_gt (hd_pos t)
  have hθ : ‖θ.val‖ = 1 := by
    have hmem : θ.val ∈ Metric.sphere (0 : Vec 3) 1 := θ.property
    simpa only [dist_zero_right] using Metric.mem_sphere.mp hmem
  have hθv : ⟪θ.val, v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact htan
  constructor
  · intro t
    have hcoeff : a t ^ 2 + b t ^ 2 = 1 := by
      change (m t / d t) ^ 2 + (t / d t) ^ 2 = 1
      rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 (hd_ne t))]
      dsimp [m, d]
      ring
    have hsq : ‖c t‖ ^ 2 = 1 := calc
      ‖c t‖ ^ 2 = ⟪c t, c t⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = a t ^ 2 + b t ^ 2 := by
        change ⟪a t • θ.val + b t • v, a t • θ.val + b t • v⟫_ℝ = a t ^ 2 + b t ^ 2
        simp only [inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, hθv, htan]
        simp only [real_inner_self_eq_norm_sq, hθ, hv]
        ring
      _ = 1 := hcoeff
    change c t ∈ Metric.sphere (0 : Vec 3) 1
    rw [Metric.mem_sphere, dist_zero_right]
    have hfactor : (‖c t‖ - 1) * (‖c t‖ + 1) = 0 := by
      linarith only [hsq]
    rcases mul_eq_zero.mp hfactor with h | h
    · exact sub_eq_zero.mp h
    · linarith only [h, norm_nonneg (c t)]
  · have hquarter (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 / 4) (t / 2) t := by
      convert ((hasDerivAt_id' t).pow 2).div_const 4 using 1 <;> norm_num <;> ring
    have hd' (t : ℝ) : HasDerivAt d (t / 2) t := by
      change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) + (fun s : ℝ => s ^ 2 / 4))
        (t / 2) t
      simpa only [zero_add] using (hasDerivAt_const t (1 : ℝ)).add (hquarter t)
    have hm' (t : ℝ) : HasDerivAt m (-(t / 2)) t := by
      change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - (fun s : ℝ => s ^ 2 / 4))
        (-(t / 2)) t
      simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).sub (hquarter t)
    have ha' (t : ℝ) : HasDerivAt a (-t / d t ^ 2) t := by
      have hnum : -(t / 2) * d t - m t * (t / 2) = -t := by
        dsimp [d, m]
        ring
      change HasDerivAt (m / d) (-t / d t ^ 2) t
      simpa only [hnum] using (hm' t).div (hd' t) (hd_ne t)
    have hb' (t : ℝ) : HasDerivAt b (m t / d t ^ 2) t := by
      have hnum : 1 * d t - t * (t / 2) = m t := by
        dsimp [d, m]
        ring
      change HasDerivAt ((fun s : ℝ => s) / d) (m t / d t ^ 2) t
      simpa only [hnum] using (hasDerivAt_id' t).div (hd' t) (hd_ne t)
    have hd_zero : d 0 = 1 := by norm_num [d]
    have hm_zero : m 0 = 1 := by norm_num [m]
    have hda : HasDerivAt (deriv a) (-1) 0 := by
      have h : deriv a = fun t => -t / d t ^ 2 := funext fun t => (ha' t).deriv
      rw [h]
      convert (hasDerivAt_id' (0 : ℝ)).neg.div ((hd' 0).pow 2)
        (pow_ne_zero 2 (hd_ne 0)) using 1 <;> norm_num [hd_zero]
    have hdb : HasDerivAt (deriv b) 0 0 := by
      have h : deriv b = fun t => m t / d t ^ 2 := funext fun t => (hb' t).deriv
      rw [h]
      convert (hm' 0).div ((hd' 0).pow 2) (pow_ne_zero 2 (hd_ne 0)) using 1 <;>
        norm_num [hd_zero, hm_zero]
    have hc_zero : c 0 = θ.val := by
      simp [c, a, b, hd_zero, hm_zero]
    have hc_deriv : deriv c = fun t => deriv a t • θ.val + deriv b t • v := by
      funext t
      rw [(ha' t).deriv, (hb' t).deriv]
      exact (((ha' t).smul_const θ.val).add ((hb' t).smul_const v)).deriv
    have hc_vel : deriv c 0 = v := by
      rw [hc_deriv]
      simp [(ha' 0).deriv, (hb' 0).deriv, hd_zero, hm_zero]
    have hc_acc : iteratedDeriv 2 c 0 = -θ.val := by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      rw [hc_deriv]
      change deriv ((fun t : ℝ => deriv a t • θ.val) + (fun t : ℝ => deriv b t • v))
        0 = -θ.val
      simpa only [neg_smul, one_smul, zero_smul, add_zero] using
        ((hda.smul_const θ.val).add (hdb.smul_const v)).deriv
    have hd_smooth : ContDiff ℝ 2 d := by
      simp only [d, div_eq_mul_inv]
      fun_prop
    have hm_smooth : ContDiff ℝ 2 m := by
      simp only [m, div_eq_mul_inv]
      fun_prop
    have ha_smooth : ContDiff ℝ 2 a := hm_smooth.div hd_smooth hd_ne
    have hb_smooth : ContDiff ℝ 2 b := contDiff_id.div hd_smooth hd_ne
    have hc_smooth : ContDiff ℝ 2 c :=
      (ha_smooth.smul contDiff_const).add (hb_smooth.smul contDiff_const)
    have hF_at : ContDiffAt ℝ 2 F (c 0) := hF.contDiffAt
    have hc_at : ContDiffAt ℝ 2 c 0 := hc_smooth.contDiffAt
    have hchain := TauCeti.iteratedDeriv_two_comp hF_at hc_at
    simp only [hc_vel, hc_acc, hc_zero, map_neg] at hchain
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, sub_eq_add_neg, add_comm] using hchain

end Schauder
