import Schauder.PDE.Heat.ScalarCutoff.HeatCutoffSourceFixedTimeGradient
import Schauder.PDE.Heat.Convolution.HeatGradientSourceSegmentIntegral
import Schauder.PDE.Heat.Convolution.HeatScalarSourceSegmentFubini
import Schauder.PDE.Heat.Kernel.HeatDirectionalHessianZeroMomentScaling

namespace Schauder

open MeasureTheory

/-- At positive time, a spatial increment of the directional heat-gradient
convolution is bounded by the unit-time Hessian moment in the normalized direction. -/
theorem norm_heatGradient_cutoffSource_sub_le_normalizedHessianMoment
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V] {S : Vec n → V} {M : ℝ}
    (hS : AEStronglyMeasurable S volume) (hM : ∀ᵐ z ∂volume, ‖S z‖ ≤ M)
    (hM₀ : 0 ≤ M) {t : ℝ} (ht : 0 < t) (x y d : Vec n) :
    ‖(∫ z, fderiv ℝ (heatKernel t) (x - z) d • S z) -
      (∫ z, fderiv ℝ (heatKernel t) (y - z) d • S z)‖ ≤
      (M * ‖x - y‖ / t) * (∫ w : Vec n,
        ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) w (‖x - y‖⁻¹ • (x - y)) d‖) := by
  classical
  by_cases hxy : x = y
  · simp [hxy]
  let S₀ := hS.mk S
  let B : Set (Vec n) := {z | ‖S₀ z‖ ≤ M}
  let A : Vec n → V := B.piecewise S₀ (fun _ => 0)
  have hS₀ : StronglyMeasurable S₀ := hS.stronglyMeasurable_mk
  have hB : MeasurableSet B := measurableSet_le hS₀.norm.measurable measurable_const
  have hA : StronglyMeasurable A := hS₀.piecewise hB stronglyMeasurable_const
  have hAM (z : Vec n) : ‖A z‖ ≤ M := by
    by_cases hz : ‖S₀ z‖ ≤ M
    · simpa [A, B, Set.piecewise, hz] using hz
    · simpa [A, B, Set.piecewise, hz] using hM₀
  have hSA : S =ᵐ[volume] A := by
    filter_upwards [hS.ae_eq_mk, hM] with z hz hm
    change S z = S₀ z at hz
    have hzM : ‖S₀ z‖ ≤ M := by
      rw [← hz]
      exact hm
    simpa [A, B, Set.piecewise, hzM] using hz
  let K (z : Vec n) : ℝ := fderiv ℝ (heatKernel t) z d
  have hreplace (p : Vec n) :
      (∫ z, fderiv ℝ (heatKernel t) (p - z) d • S z) =
        ∫ z, K (p - z) • A z := by
    refine integral_congr_ae ?_
    filter_upwards [hSA] with z hz
    change K (p - z) • S z = K (p - z) • A z
    rw [hz]
  rw [hreplace x, hreplace y]
  have hend (p : Vec n) : Integrable (fun z => K (p - z) • A z) :=
    (integrable_and_norm_heatGradient_cutoffSource_fixedTime
      hA.aestronglyMeasurable (Filter.Eventually.of_forall hAM) hM₀ ht p d).1
  have hGaussian : ContDiff ℝ 2 (heatGaussian : Vec n → ℝ) := by
    have hsq : ContDiff ℝ 2 (fun z : Vec n => ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
    have harg : ContDiff ℝ 2 (fun z : Vec n => -(‖z‖ ^ 2) / 4) := by
      simp only [div_eq_mul_inv]
      exact hsq.neg.mul contDiff_const
    exact Real.contDiff_exp.comp harg
  have hheat : ContDiff ℝ 2 (heatKernel t : Vec n → ℝ) := by
    have hs : ContDiff ℝ 2 (fun z : Vec n => (Real.sqrt t)⁻¹ • z) := by
      have hc : ContDiff ℝ 2 (fun _ : Vec n => (Real.sqrt t)⁻¹) := contDiff_const
      have hid : ContDiff ℝ 2 (id : Vec n → Vec n) := contDiff_id
      exact hc.smul hid
    unfold heatKernel
    exact contDiff_const.mul (hGaussian.comp hs)
  have hD : ContDiff ℝ 1 (fderiv ℝ (heatKernel t : Vec n → ℝ)) :=
    hheat.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
  have hK : ContDiff ℝ 1 K :=
    (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp hD
  have hDK (z u : Vec n) :
      fderiv ℝ K z u = fderiv ℝ (fderiv ℝ (heatKernel t)) z u d := by
    have hz := (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp z
      (hD.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    exact congrArg (fun L : Vec n →L[ℝ] ℝ => L u) hz.fderiv
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let H (z : Vec n) : ℝ := fderiv ℝ (fderiv ℝ (heatKernel t)) z (x - y) d
  let F (s : ℝ) (z : Vec n) : V := H (y + s • (x - y) - z) • A z
  have hFTC :
      (∫ z, K (x - z) • A z) - (∫ z, K (y - z) • A z) =
        ∫ z, (∫ s, F s z ∂ν) := by
    have h := integral_scalarSource_convolution_sub_eq_lineFTC
      volume K A y x hK (hend y) (hend x)
    simpa only [F, H, ν, integral_smul_const, hDK,
      intervalIntegral.integral_of_le zero_le_one] using h

  -- The segment Fubini lemma uses Euclidean targets. Transport its equality
  -- back to V before taking norms, so no equivalence constant enters the bound.
  let q := Module.finrank ℝ V
  have hq : Module.finrank ℝ (Vec q) = Module.finrank ℝ V := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin q)) = q
    simp
  let L₀ : Vec q ≃ₗ[ℝ] V := by
    apply LinearEquiv.ofFinrankEq
    exact hq
  let L : Vec q ≃L[ℝ] V := L₀.toContinuousLinearEquiv
  let Q (z : Vec n) : Vec q := L.symm (A z)
  have hQ : StronglyMeasurable Q := L.symm.continuous.comp_stronglyMeasurable hA
  let N : NNReal := ⟨‖L.symm.toContinuousLinearMap‖ * M,
    mul_nonneg (norm_nonneg _) hM₀⟩
  have hQN : ∀ᵐ z ∂volume, ‖Q z‖ ≤ (N : ℝ) :=
    Filter.Eventually.of_forall fun z => by
      change ‖L.symm.toContinuousLinearMap (A z)‖ ≤ ‖L.symm.toContinuousLinearMap‖ * M
      exact (L.symm.toContinuousLinearMap.le_opNorm (A z)).trans
        (mul_le_mul_of_nonneg_left (hAM z) (norm_nonneg _))
  let FQ (s : ℝ) (z : Vec n) : Vec q := H (y + s • (x - y) - z) • Q z
  obtain ⟨_, hswapQ⟩ :=
    integrable_and_integral_swap_scalarSource_directionalHessian_segment
      n q t ht y x d Q N hQ.aestronglyMeasurable hQN
  have hFL (s : ℝ) (z : Vec n) : F s z = L (FQ s z) := by
    change H (y + s • (x - y) - z) • A z =
      L (H (y + s • (x - y) - z) • L.symm (A z))
    rw [map_smul, L.apply_symm_apply]
  have hswap : (∫ s, (∫ z, F s z) ∂ν) = ∫ z, (∫ s, F s z ∂ν) := by
    simp only [hFL, ContinuousLinearEquiv.integral_comp_comm]
    exact congrArg (fun v : Vec q => L v) hswapQ
  have hsegment :
      (∫ z, K (x - z) • A z) - (∫ z, K (y - z) • A z) =
        ∫ s in Set.Icc (0 : ℝ) 1, (∫ z, F s z) := by
    rw [hFTC, ← hswap, integral_Icc_eq_integral_Ioc]
  have hH : Integrable H := integrable_heatKernel_directional_hessian ht (x - y) d
  have hbound :
      ‖∫ s in Set.Icc (0 : ℝ) 1, (∫ z, F s z)‖ ≤
        M * (∫ z : Vec n, ‖H z‖) :=
    norm_integral_scalarSource_segment_le_kernelMoment y (x - y) H A M hH hA hM₀ hAM

  let e : Vec n := ‖x - y‖⁻¹ • (x - y)
  let J (r : ℝ) (z : Vec n) : ℝ := fderiv ℝ (fderiv ℝ (heatKernel r)) z e d
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hdir : x - y = ‖x - y‖ • e := by
    symm
    simp only [e, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hscalar (z : Vec n) : H z = ‖x - y‖ * J t z := by
    calc
      fderiv ℝ (fderiv ℝ (heatKernel t)) z (x - y) d =
          fderiv ℝ (fderiv ℝ (heatKernel t)) z (‖x - y‖ • e) d :=
        congrArg (fun u : Vec n => fderiv ℝ (fderiv ℝ (heatKernel t)) z u d) hdir
      _ = _ := by
        simp only [J, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hmoment :
      (∫ z : Vec n, ‖H z‖) = ‖x - y‖ * (∫ z : Vec n, ‖J t z‖) := by
    calc
      (∫ z : Vec n, ‖H z‖) = ∫ z : Vec n, ‖x - y‖ * ‖J t z‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        change ‖H z‖ = ‖x - y‖ * ‖J t z‖
        rw [hscalar z, norm_mul, Real.norm_of_nonneg hr.le]
      _ = _ := by rw [integral_const_mul]
  have hscale :
      (∫ z : Vec n, ‖J t z‖) = t⁻¹ * (∫ z : Vec n, ‖J 1 z‖) :=
    integral_norm_heatKernel_directional_hessian_eq_inv_time_mul_unit ht e d
  calc
    _ = ‖∫ s in Set.Icc (0 : ℝ) 1, (∫ z, F s z)‖ := congrArg norm hsegment
    _ ≤ M * (∫ z : Vec n, ‖H z‖) := hbound
    _ = (M * ‖x - y‖ / t) * (∫ z : Vec n, ‖J 1 z‖) := by
      rw [hmoment, hscale, div_eq_mul_inv]
      ring

end Schauder
