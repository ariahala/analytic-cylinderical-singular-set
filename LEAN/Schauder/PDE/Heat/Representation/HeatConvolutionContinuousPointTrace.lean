import Schauder.PDE.Heat.Kernel.HeatKernelScaling
import Schauder.PDE.Heat.Representation.HeatConvolutionInitialTrace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Schauder

open Filter MeasureTheory
open scoped Topology

private theorem unitHeatKernel_mass (N : ℕ) :
    (∫ w : Vec N, heatKernel 1 w ∂volume) = 1 := by
  first
  | apply heatKernel_integral_one <;> (norm_num <;> done)
  | by_cases hN : N = 0
    · subst N
      have hz (w : Vec 0) : w = 0 := by
        ext i
        exact Fin.elim0 i
      have huniv : (Set.univ : Set (Vec 0)) = {0} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨Set.mem_univ _, fun w _ => hz w⟩
      have hc : IsCompact (Set.univ : Set (Vec 0)) :=
        huniv.symm ▸ isCompact_singleton
      letI : IsFiniteMeasure (volume : Measure (Vec 0)) := ⟨hc.measure_lt_top⟩
      have hG (w : Vec 0) : heatGaussian w = 1 := by
        rw [hz w]
        simpa only [smul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
          neg_zero, zero_div, Real.exp_zero] using
          heatGaussian_inv_sqrt_smul (by norm_num : (0 : ℝ) < 1) (0 : Vec 0)
      have hGint : Integrable (heatGaussian (N := 0)) :=
        (integrable_const (1 : ℝ)).congr (Eventually.of_forall fun w => (hG w).symm)
      have hGpos (w : Vec 0) : 0 < heatGaussian w := by
        rw [hG w]
        exact zero_lt_one
      have hs : Function.support (heatGaussian (N := 0)) = Set.univ :=
        Set.eq_univ_of_forall fun w => (hGpos w).ne'
      have hI : 0 < ∫ w : Vec 0, heatGaussian w := by
        rw [integral_pos_iff_support_of_nonneg (fun w => (hGpos w).le) hGint, hs]
        exact isOpen_univ.measure_pos volume Set.univ_nonempty
      simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul,
        integral_const_mul]
      exact inv_mul_cancel₀ hI.ne'
    · letI : NeZero N := ⟨hN⟩
      apply heatKernel_integral_one <;> norm_num

/-- The heat-kernel convolution of a bounded measurable function converges to
its initial value at every point where the function is continuous. -/
theorem tendsto_heatKernel_convolution_at_continuous_point {N m : ℕ}
    {u : Vec N → Vec m} (hu : Measurable u) (x : Vec N) {M : ℝ}
    (hM : ∀ y, ‖u y‖ ≤ M) (hux : ContinuousAt u x) :
    Tendsto (fun t : ℝ => ∫ y : Vec N, heatKernel t (x - y) • u y ∂volume)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (u x)) := by
  have hmass := unitHeatKernel_mass N
  have hk : Integrable (heatKernel (N := N) 1) := by
    by_contra h
    rw [integral_undef h] at hmass
    exact zero_ne_one hmass
  let g (t : ℝ) (w : Vec N) : Vec m :=
    heatKernel 1 w • u (x - Real.sqrt t • w)
  have hchange (t : ℝ) (ht : 0 < t) :
      (∫ y : Vec N, heatKernel t (x - y) • u y ∂volume) =
        ∫ w : Vec N, g t w ∂volume := by
    let a : ℝ := Real.sqrt t
    have ha : 0 < a := Real.sqrt_pos.2 ht
    let J : ℝ := a ^ Module.finrank ℝ (Vec N)
    have hJ : J ≠ 0 := pow_ne_zero _ ha.ne'
    have hpoint (z : Vec N) :
        heatKernel t z • u (x - z) = J⁻¹ • g t (a⁻¹ • z) := by
      have hz : a • (a⁻¹ • z) = z := by
        rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      rw [heatKernel_eq_inv_sqrt_pow_mul_unit ht, mul_smul]
      change _ = J⁻¹ • (heatKernel 1 (a⁻¹ • z) • u (x - a • (a⁻¹ • z)))
      rw [hz]
    have hdil : (∫ z : Vec N, g t (a⁻¹ • z) ∂volume) =
        J • ∫ w : Vec N, g t w ∂volume :=
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Vec N)) (g t) ha.le
    calc
      (∫ y : Vec N, heatKernel t (x - y) • u y ∂volume) =
          ∫ z : Vec N, heatKernel t z • u (x - z) ∂volume := by
        simpa only [sub_sub_cancel] using
          (integral_sub_left_eq_self (fun z : Vec N => heatKernel t z • u (x - z))
            (volume : Measure (Vec N)) x)
      _ = ∫ w : Vec N, g t w ∂volume := by
        simp_rw [hpoint]
        -- The dilation contributes `J`, canceling the kernel prefactor `J⁻¹`.
        rw [integral_smul, hdil, smul_smul, inv_mul_cancel₀ hJ, one_smul]
  have hmeas (t : ℝ) : AEStronglyMeasurable (g t) (volume : Measure (Vec N)) := by
    have haff : Continuous (fun w : Vec N => x - Real.sqrt t • w) :=
      continuous_const.sub (continuous_id.const_smul (Real.sqrt t))
    exact hk.aestronglyMeasurable.smul (hu.comp haff.measurable).aestronglyMeasurable
  have hbound (t : ℝ) (w : Vec N) : ‖g t w‖ ≤ M * ‖heatKernel 1 w‖ := by
    change ‖heatKernel 1 w • u (x - Real.sqrt t • w)‖ ≤ M * ‖heatKernel 1 w‖
    rw [norm_smul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hpointwise (w : Vec N) :
      Tendsto (fun t : ℝ => g t w) (𝓝[Set.Ioi (0 : ℝ)] 0)
        (𝓝 (heatKernel 1 w • u x)) := by
    have hcont : Continuous (fun t : ℝ => x - Real.sqrt t • w) :=
      continuous_const.sub (Real.continuous_sqrt.smul continuous_const)
    have hpath : Tendsto (fun t : ℝ => x - Real.sqrt t • w)
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 x) := by
      simpa only [Real.sqrt_zero, zero_smul, sub_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.smul (hux.tendsto.comp hpath)
  have hlimit : Tendsto (fun t : ℝ => ∫ w : Vec N, g t w ∂volume)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (∫ w : Vec N, heatKernel 1 w • u x ∂volume)) := by
    exact tendsto_integral_filter_of_dominated_convergence
      (fun w : Vec N => M * ‖heatKernel 1 w‖)
      (Eventually.of_forall hmeas)
      (Eventually.of_forall fun t => Eventually.of_forall (hbound t))
      (hk.norm.const_mul M) (Eventually.of_forall hpointwise)
  have hconst : (∫ w : Vec N, heatKernel 1 w • u x ∂volume) = u x := by
    rw [integral_smul_const, hmass, one_smul]
  have hpos : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, t ∈ Set.Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  rw [hconst] at hlimit
  exact (tendsto_congr' (hpos.mono fun t ht => hchange t ht)).2 hlimit

end Schauder
