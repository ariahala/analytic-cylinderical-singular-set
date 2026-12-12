import Schauder.Basic

namespace Schauder

open MeasureTheory Filter
open scoped Topology

/-- The weighted radial primitive differentiates to the radially weighted
integrand at every interior radius. -/
theorem hasDerivAt_weighted_radialFlux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (hk : 2 ≤ k) (g : ℝ → E) (hg : ContinuousOn g (Set.Icc 0 1))
    (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) :
    HasDerivAt
      (fun ρ : ℝ => ρ ^ (k - 1) • (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * ρ)))
      (r ^ (k - 2) • g r) r := by
  have hk' : k - 1 = (k - 2) + 1 := by omega
  have hdilate (ρ : ℝ) :
      ρ ^ (k - 1) • (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * ρ)) =
        ∫ t in (0 : ℝ)..ρ, t ^ (k - 2) • g t := by
    have hintegrand :
        (fun s : ℝ => ρ ^ (k - 2) • (s ^ (k - 2) • g (s * ρ))) =
          (fun s : ℝ => (s * ρ) ^ (k - 2) • g (s * ρ)) := by
      funext s
      rw [mul_pow, mul_comm (s ^ (k - 2)) (ρ ^ (k - 2)), mul_smul]
    calc
      _ = ρ • (ρ ^ (k - 2) • (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * ρ))) := by
        rw [hk', pow_succ', mul_smul]
      _ = ρ • (∫ s in (0 : ℝ)..1, (s * ρ) ^ (k - 2) • g (s * ρ)) := by
        rw [← intervalIntegral.integral_smul, hintegrand]
      _ = _ := by
        simpa only [zero_mul, one_mul] using
          (intervalIntegral.smul_integral_comp_mul_right
            (f := fun t : ℝ => t ^ (k - 2) • g t) (a := (0 : ℝ)) (b := 1) ρ)
  let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hclamp : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem (t : ℝ) : clamp t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp t = t := by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hgclamp : Continuous (g ∘ clamp) :=
    continuousOn_univ.mp (hg.comp hclamp.continuousOn (fun t _ => hclamp_mem t))
  let F : ℝ → E := fun t => t ^ (k - 2) • g (clamp t)
  have hF : Continuous F := (continuous_id.pow (k - 2)).smul hgclamp
  have hF_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      F t = t ^ (k - 2) • g t := by
    simp only [F, hclamp_eq ht]
  have hFTC : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, F t) (F r) r :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 r)
      hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have heq :
      (fun ρ : ℝ => ρ ^ (k - 1) • (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * ρ)))
        =ᶠ[𝓝 r] (fun ρ : ℝ => ∫ t in (0 : ℝ)..ρ, F t) := by
    filter_upwards [Ioo_mem_nhds hr₀ hr₁] with ρ hρ
    change 0 < ρ ∧ ρ < 1 at hρ
    rw [hdilate ρ]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hρ.1.le] at ht
    exact (hF_eq ⟨ht.1, ht.2.trans hρ.2.le⟩).symm
  rw [← hF_eq ⟨hr₀.le, hr₁.le⟩]
  exact hFTC.congr_of_eventuallyEq heq

end Schauder
