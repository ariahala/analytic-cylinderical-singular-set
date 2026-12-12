import Schauder.PDE.Radial.Flux.RadialFluxPrimitive

namespace Schauder

/-- Radial integration by parts on `[0, R]` with no boundary term at the axis. -/
theorem radialFlux_interval_weak_identity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (hk : 2 ≤ k) (R : ℝ) (hR : 0 < R)
    (g : ℝ → E) (hg : ContinuousOn g (Set.Icc 0 R))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψR : ψ R = 0) :
    (∫ r in (0 : ℝ)..R, (r ^ (k - 1) * deriv ψ r) •
      (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * r))) =
      -(∫ r in (0 : ℝ)..R, (r ^ (k - 2) * ψ r) • g r) := by
  have hk' : k - 1 = (k - 2) + 1 := by omega
  let b (r : ℝ) : E := ∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * r)
  -- A continuous extension allows the ordinary derivative FTC at both endpoints.
  let clamp : ℝ → ℝ := fun t => max 0 (min R t)
  have hclamp : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem (t : ℝ) : clamp t ∈ Set.Icc (0 : ℝ) R :=
    ⟨le_max_left _ _, max_le hR.le (min_le_left _ _)⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) R) : clamp t = t := by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hgclamp : Continuous (g ∘ clamp) :=
    continuousOn_univ.mp (hg.comp hclamp.continuousOn (fun t _ => hclamp_mem t))
  let F : ℝ → E := fun t => t ^ (k - 2) • g (clamp t)
  have hF : Continuous F := (continuous_id.pow (k - 2)).smul hgclamp
  have hF_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) R) :
      F t = t ^ (k - 2) • g t := by
    simp only [F, hclamp_eq ht]
  let P (r : ℝ) : E := ∫ t in (0 : ℝ)..r, F t
  have hP0 : P 0 = 0 := intervalIntegral.integral_same
  have hP_eq (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) R) :
      r ^ (k - 1) • b r = P r := by
    rcases eq_or_lt_of_le hr.1 with hr₀ | hr₀
    · subst r
      simp only [hk', pow_succ', zero_mul, zero_smul, hP0]
    · have hintegrand :
          (fun s : ℝ => r ^ (k - 2) • (s ^ (k - 2) • g (s * r))) =
            (fun s : ℝ => (s * r) ^ (k - 2) • g (s * r)) := by
        funext s
        rw [mul_pow, mul_comm (s ^ (k - 2)) (r ^ (k - 2)), mul_smul]
      calc
        r ^ (k - 1) • b r = r • (r ^ (k - 2) • b r) := by
          rw [hk', pow_succ', mul_smul]
        _ = r • (∫ s in (0 : ℝ)..1, (s * r) ^ (k - 2) • g (s * r)) := by
          change (r • (r ^ (k - 2) •
            (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * r)))) = _
          rw [← intervalIntegral.integral_smul, hintegrand]
        _ = ∫ t in (0 : ℝ)..r, t ^ (k - 2) • g t := by
          rw [intervalIntegral.integral_comp_mul_right
            (f := fun t : ℝ => t ^ (k - 2) • g t) (a := (0 : ℝ)) (b := 1) hr₀.ne',
            smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul, zero_mul, one_mul]
        _ = P r := by
          change _ = ∫ t in (0 : ℝ)..r, F t
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hr₀.le] at ht
          exact (hF_eq ⟨ht.1, ht.2.trans hr.2⟩).symm
  have hP : Continuous P :=
    intervalIntegral.continuous_primitive (fun a b => hF.intervalIntegrable a b) 0
  have hP' (r : ℝ) : HasDerivAt P (F r) r :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 r)
      hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
  let A (r : ℝ) : E := deriv ψ r • P r
  let B (r : ℝ) : E := ψ r • F r
  have hA : IntervalIntegrable A MeasureTheory.volume 0 R :=
    (hψ'.smul hP).intervalIntegrable 0 R
  have hB : IntervalIntegrable B MeasureTheory.volume 0 R :=
    (hψ.continuous.smul hF).intervalIntegrable 0 R
  have hproduct (r : ℝ) : HasDerivAt (fun t : ℝ => ψ t • P t) (A r + B r) r := by
    have h := (hψd r).hasDerivAt.smul (hP' r)
    first
    | exact h
    | rw [add_comm (A r) (B r)]
      exact h
  have hsum : (∫ r in (0 : ℝ)..R, A r) + (∫ r in (0 : ℝ)..R, B r) = 0 := by
    calc
      _ = ∫ r in (0 : ℝ)..R, A r + B r := (intervalIntegral.integral_add hA hB).symm
      _ = ψ R • P R - ψ 0 • P 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hproduct r) (hA.add hB)
      _ = 0 := by simp only [hψR, hP0, zero_smul, smul_zero, sub_zero]
  have hleft :
      (∫ r in (0 : ℝ)..R, (r ^ (k - 1) * deriv ψ r) • b r) =
        ∫ r in (0 : ℝ)..R, A r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hR.le] at hr
    change (r ^ (k - 1) * deriv ψ r) • b r = deriv ψ r • P r
    rw [← hP_eq r hr, smul_smul, mul_comm (deriv ψ r) (r ^ (k - 1))]
  have hright :
      (∫ r in (0 : ℝ)..R, (r ^ (k - 2) * ψ r) • g r) =
        ∫ r in (0 : ℝ)..R, B r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hR.le] at hr
    change (r ^ (k - 2) * ψ r) • g r = ψ r • F r
    rw [hF_eq hr, smul_smul, mul_comm (ψ r) (r ^ (k - 2))]
  change (∫ r in (0 : ℝ)..R, (r ^ (k - 1) * deriv ψ r) • b r) =
    -(∫ r in (0 : ℝ)..R, (r ^ (k - 2) * ψ r) • g r)
  rw [hleft, hright]
  simpa only [add_sub_cancel_right, zero_sub] using
    congrArg (fun x : E => x - (∫ r in (0 : ℝ)..R, B r)) hsum

end Schauder
