import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# An analytic obstruction with integrating curves in all directions
-/

namespace Schauder.Analyticity

open Filter Asymptotics
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the zero set of an analytic map contains a differentiable curve through
zero in every direction, the map vanishes near zero. This supplies the
obstruction-vanishing step after solving the complementary equation. -/
theorem analytic_eventually_zero_of_curves
    {f : E → F} (ha : AnalyticAt ℝ f 0)
    (hcurves : ∀ v : E, ∃ b : ℝ → E,
      b 0 = 0 ∧ HasDerivAt b v 0 ∧ ∀ᶠ t in 𝓝 0, f (b t) = 0) :
    ∀ᶠ x in 𝓝 0, f x = 0 := by
  obtain ⟨p, hp⟩ := ha
  have hdiag (n : ℕ) : ∀ v : E, p n (fun _ => v) = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v
      obtain ⟨b, hb₀, hb, hzero⟩ := hcurves v
      have hsum (x : E) : p.partialSum (n + 1) x = p n (fun _ => x) := by
        apply Finset.sum_eq_single n
        · intro m hm hmn
          exact ih m ((Finset.mem_range_succ_iff.mp hm).lt_of_ne hmn) x
        · exact fun hn => False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_self _)))
      have hrem := hp.isBigO_sub_partialSum_pow (n + 1)
      simp only [zero_add, hsum] at hrem
      obtain ⟨C, hC, hrem⟩ := hrem.exists_pos
      have hblim : Tendsto b (𝓝 0) (𝓝 0) := hb₀ ▸ hb.continuousAt
      have hbound : ∀ᶠ t in 𝓝 0, ‖p n (fun _ => b t)‖ ≤ C * ‖b t‖ ^ (n + 1) := by
        filter_upwards [hblim.eventually hrem.bound, hzero] with t ht ht₀
        simpa [ht₀, norm_pow, norm_norm] using ht
      have hslope : Tendsto (fun t : ℝ => t⁻¹ • b t) (𝓝[≠] 0) (𝓝 v) := by
        simpa [hb₀] using hb.tendsto_slope_zero
      have hslopeBound : ∀ᶠ t in 𝓝[≠] 0, ‖t⁻¹ • b t‖ ≤ ‖v‖ + 1 :=
        (hslope.norm.eventually_lt_const (by linarith)).mono fun _ ht => ht.le
      have hnormLimit : Tendsto (fun t : ℝ => ‖t‖ * (C * (‖v‖ + 1) ^ (n + 1)))
          (𝓝[≠] 0) (𝓝 0) := by
        simpa using
          ((continuousAt_id.norm.tendsto : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 ‖(0 : ℝ)‖)).mul_const
            (C * (‖v‖ + 1) ^ (n + 1))).mono_left nhdsWithin_le_nhds
      have hplim : Tendsto (fun t : ℝ => p n (fun _ => t⁻¹ • b t)) (𝓝[≠] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hnormLimit
        filter_upwards [hbound.filter_mono nhdsWithin_le_nhds, hslopeBound,
          self_mem_nhdsWithin] with t ht hts ht₀
        have htn : t ≠ 0 := ht₀
        have hbEq : b t = t • (t⁻¹ • b t) := by rw [smul_inv_smul₀ htn]
        have hpow : 0 < ‖t‖ ^ n := pow_pos (norm_pos_iff.mpr htn) _
        apply (mul_le_mul_iff_right₀ hpow).mp
        calc
          ‖t‖ ^ n * ‖p n (fun _ => t⁻¹ • b t)‖ =
              ‖p n (fun _ => b t)‖ := by
            conv_rhs => rw [hbEq]
            rw [(p n).map_smul_univ (fun _ => t)]
            simp [norm_smul, norm_pow]
          _ ≤ C * ‖b t‖ ^ (n + 1) := ht
          _ = ‖t‖ ^ n * (‖t‖ * (C * ‖t⁻¹ • b t‖ ^ (n + 1))) := by
            conv_lhs => rw [hbEq]
            simp only [norm_smul, mul_pow, pow_succ]
            ring
          _ ≤ ‖t‖ ^ n * (‖t‖ * (C * (‖v‖ + 1) ^ (n + 1))) := by
            gcongr
      have hpcont : Continuous fun x : E => p n (fun _ => x) :=
        (p n).coe_continuous.comp (continuous_pi fun _ => continuous_id)
      exact tendsto_nhds_unique (hpcont.continuousAt.tendsto.comp hslope) hplim
  filter_upwards [hp.eventually_hasSum] with x hx
  simp only [zero_add, hdiag] at hx
  exact hx.unique hasSum_zero
end Schauder.Analyticity
