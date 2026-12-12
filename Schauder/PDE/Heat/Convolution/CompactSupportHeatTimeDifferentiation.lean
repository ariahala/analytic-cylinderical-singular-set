import Schauder.PDE.Heat.Kernel.HeatKernelTimeDerivative
import Schauder.PDE.Heat.Kernel.HeatEquationByDilation
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-- The positive-time derivative of the heat convolution with compactly supported
integrable data is the convolution with the coordinate Laplacian of the kernel. -/
theorem hasDerivAt_heatKernel_convolution_of_integrable_compactSupport
    {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Vec N → E} (hu : Integrable u) (hcu : HasCompactSupport u)
    (x : Vec N) {t : ℝ} (ht : 0 < t) :
    let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
    HasDerivAt (fun s : ℝ => ∫ y, heatKernel s (x - y) • u y)
      (∫ y, (∑ i : Fin N, fderiv ℝ
        (fun z : Vec N => fderiv ℝ (heatKernel t) z (e i)) (x - y) (e i)) • u y) t := by
  let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
  let S := Ioo (t / 2) (3 * t / 2)
  let W := Icc (t / 2) (3 * t / 2) ×ˢ tsupport u
  let P := Ioi (0 : ℝ) ×ˢ (univ : Set (Vec N))
  let K (p : ℝ × Vec N) := heatKernel p.1 (x - p.2)
  let C (p : ℝ × Vec N) :=
    ‖x - p.2‖ ^ 2 / (4 * p.1 ^ 2) - (Module.finrank ℝ (Vec N) : ℝ) / (2 * p.1)
  let D (p : ℝ × Vec N) := C p * K p
  have ht₂ : 0 < t / 2 := by linarith only [ht]
  have htS : t ∈ S := ⟨by linarith only [ht], by linarith only [ht]⟩
  have hS : S ∈ 𝓝 t := Ioo_mem_nhds htS.1 htS.2
  have hpos {s : ℝ} (hs : s ∈ S) : 0 < s := ht₂.trans hs.1

  have htime : Continuous (fun p : ℝ × Vec N => p.1) := continuous_fst
  have hspace : Continuous (fun p : ℝ × Vec N => x - p.2) :=
    continuous_const.sub continuous_snd
  have hnormSq : Continuous (fun p : ℝ × Vec N => ‖x - p.2‖ ^ 2) :=
    hspace.norm.pow 2
  have hfourTime : Continuous (fun p : ℝ × Vec N => (4 : ℝ) * p.1) :=
    continuous_const.mul htime
  have hfourTimeSq : Continuous (fun p : ℝ × Vec N => (4 : ℝ) * p.1 ^ 2) :=
    continuous_const.mul (htime.pow 2)
  have htwoTime : Continuous (fun p : ℝ × Vec N => (2 : ℝ) * p.1) :=
    continuous_const.mul htime
  have hfour : (4 : ℝ) ≠ 0 := by norm_num
  have htwo : (2 : ℝ) ≠ 0 := by norm_num

  have hK : ContinuousOn K P := by
    let I : ℝ := ∫ z : Vec N, heatGaussian z
    have hunit (z : Vec N) : heatKernel 1 z = I⁻¹ * heatGaussian z := by
      simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul, I]
    let A (p : ℝ × Vec N) :=
      ((Real.sqrt p.1) ^ Module.finrank ℝ (Vec N))⁻¹ *
        (I⁻¹ * Real.exp (-(‖x - p.2‖ ^ 2) / (4 * p.1)))
    have hKA (p : ℝ × Vec N) (hp : p ∈ P) : K p = A p := by
      have hp₀ : 0 < p.1 := hp.1
      dsimp only [K, A]
      rw [heatKernel_eq_inv_sqrt_pow_mul_unit hp₀, hunit, heatGaussian_inv_sqrt_smul hp₀]
    have hA : ContinuousOn A P := by
      intro p hp
      have hp₀ : 0 < p.1 := hp.1
      have hpow : ContinuousAt
          (fun q : ℝ × Vec N => Real.sqrt q.1 ^ Module.finrank ℝ (Vec N)) p :=
        ((Real.continuous_sqrt.comp htime).pow (Module.finrank ℝ (Vec N))).continuousAt
      have hquot : ContinuousAt
          (fun q : ℝ × Vec N => -(‖x - q.2‖ ^ 2) / (4 * q.1)) p :=
        hnormSq.neg.continuousAt.div hfourTime.continuousAt (mul_ne_zero hfour hp₀.ne')
      exact ((hpow.inv₀ (pow_ne_zero _ (Real.sqrt_pos.2 hp₀).ne')).mul
        (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp hquot))).continuousWithinAt
    exact hA.congr hKA
  have hC : ContinuousOn C P := by
    intro p hp
    have hp₀ : 0 < p.1 := hp.1
    have h₁ : ContinuousAt (fun q : ℝ × Vec N => ‖x - q.2‖ ^ 2 / (4 * q.1 ^ 2)) p :=
      hnormSq.continuousAt.div hfourTimeSq.continuousAt
        (mul_ne_zero hfour (pow_ne_zero 2 hp₀.ne'))
    have hdim : ContinuousAt
        (fun _ : ℝ × Vec N => (Module.finrank ℝ (Vec N) : ℝ)) p :=
      continuousAt_const
    have h₂ : ContinuousAt
        (fun q : ℝ × Vec N => (Module.finrank ℝ (Vec N) : ℝ) / (2 * q.1)) p :=
      hdim.div htwoTime.continuousAt (mul_ne_zero htwo hp₀.ne')
    exact (h₁.sub h₂).continuousWithinAt
  have hD : ContinuousOn D P := hC.mul hK

  -- Compactness bounds the scalar factors; off the support the products are zero.
  have hW : IsCompact W := isCompact_Icc.prod hcu
  have hWP : W ⊆ P := fun p hp => ⟨ht₂.trans_le hp.1.1, mem_univ p.2⟩
  have hbound (f : ℝ × Vec N → ℝ) (hf : ContinuousOn f P) :
      ∃ M : ℝ, ∀ s ∈ S, ∀ y : Vec N, ‖f (s, y) • u y‖ ≤ M * ‖u y‖ := by
    obtain ⟨M, hM⟩ := bddAbove_def.mp (hW.bddAbove_image (hf.mono hWP).norm)
    refine ⟨M, ?_⟩
    intro s hs y
    by_cases hy : y ∈ tsupport u
    · have hmem : (s, y) ∈ W := ⟨⟨hs.1.le, hs.2.le⟩, hy⟩
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM _ ⟨(s, y), hmem, rfl⟩) (norm_nonneg _)
    · have hzero : u y = 0 := by
        by_contra hne
        exact hy (subset_closure (show y ∈ Function.support u from hne))
      simp only [hzero, smul_zero, norm_zero, mul_zero, le_refl]
  obtain ⟨M, hM⟩ := hbound K hK
  obtain ⟨B, hB⟩ := hbound D hD

  let F (s : ℝ) (y : Vec N) := K (s, y) • u y
  let F' (s : ℝ) (y : Vec N) := D (s, y) • u y
  have hmeas (f : ℝ × Vec N → ℝ) (hf : ContinuousOn f P) (s : ℝ) (hs : 0 < s) :
      AEStronglyMeasurable (fun y : Vec N => f (s, y) • u y) volume := by
    have hpair : Continuous (fun y : Vec N => (s, y)) := by fun_prop
    have hslice : Continuous (fun y : Vec N => f (s, y)) :=
      continuousOn_univ.mp (hf.comp hpair.continuousOn (fun y _ => ⟨hs, mem_univ y⟩))
    exact hslice.aestronglyMeasurable.smul hu.aestronglyMeasurable
  have hFt : Integrable (F t) :=
    (hu.norm.const_mul M).mono' (hmeas K hK t ht) (Eventually.of_forall (hM t htS))
  have hFmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [hS] with s hs
    exact hmeas K hK s (hpos hs)
  have hF'meas : AEStronglyMeasurable (F' t) volume :=
    hmeas D hD t ht
  have hpointwise (y : Vec N) (s : ℝ) (hs : s ∈ S) :
      HasDerivAt (fun r : ℝ => F r y) (F' s y) s :=
    (hasDerivAt_heatKernel_time (hpos hs) (x - y)).smul_const (u y)
  have hdiff : HasDerivAt (fun s => ∫ y, F s y) (∫ y, F' t y) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hFmeas hFt hF'meas
      (Eventually.of_forall fun y s hs => hB s hs y) (hu.norm.const_mul B)
      (Eventually.of_forall hpointwise)).2

  have htrace (y : Vec N) : D (t, y) =
      ∑ i : Fin N, fderiv ℝ
        (fun z : Vec N => fderiv ℝ (heatKernel t) z (e i)) (x - y) (e i) :=
    (hasDerivAt_heatKernel_time ht (x - y)).deriv.symm.trans
      (heatKernel_time_derivative_eq_coordinate_laplacian ht (x - y))
  simpa only [F, F', K, htrace] using hdiff

end Schauder
