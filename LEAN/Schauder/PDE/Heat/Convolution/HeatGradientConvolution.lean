import Schauder.PDE.Heat.Kernel.HeatGradientMomentScaling
import Schauder.PDE.Heat.Kernel.HeatKernelScaling
import Schauder.PDE.Heat.Kernel.GaussianCancellation
import Schauder.PDE.Heat.Convolution.HolderKernelCancellation

namespace Schauder

open MeasureTheory MeasureTheory.Measure
open scoped NNReal RealInnerProductSpace

private theorem heatGaussian_hasFDerivAt_inner {N : ℕ} (u : Vec N) :
    HasFDerivAt (heatGaussian : Vec N → ℝ)
      ((-(1 : ℝ) / 2 * heatGaussian u) • innerSL ℝ u) u := by
  have h := ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (-(1 : ℝ) / 4)).exp
  have harg (z : Vec N) : (-(1 : ℝ) / 4) * ‖z‖ ^ 2 = -(‖z‖ ^ 2) / 4 := by
    ring
  have hcoeff (e : ℝ) : e * ((-(1 : ℝ) / 4) * 2) = -(1 : ℝ) / 2 * e := by
    ring
  change HasFDerivAt (fun z : Vec N => Real.exp (-(‖z‖ ^ 2) / 4))
    ((-(1 : ℝ) / 2 * Real.exp (-(‖u‖ ^ 2) / 4)) • innerSL ℝ u) u
  simpa only [harg, two_nsmul, ← two_smul ℝ, smul_smul, hcoeff] using h

private theorem heatKernel_gradient_moment_and_cancellation {N : ℕ}
    [Nontrivial (Vec N)] {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : 0 ≤ s) (v : Vec N) :
    Integrable (fun u : Vec N => ‖fderiv ℝ (heatKernel t) u‖ * ‖u‖ ^ s) ∧
      Integrable (fun u : Vec N => fderiv ℝ (heatKernel t) u v) ∧
      (∫ u : Vec N, fderiv ℝ (heatKernel t) u v) = 0 := by
  let a : ℝ := (Real.sqrt t)⁻¹
  let c : ℝ := ((Real.sqrt t) ^ N * ∫ u : Vec N, heatGaussian u)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.2 ht)
  let D : Vec N →L[ℝ] Vec N := a • ContinuousLinearMap.id ℝ (Vec N)
  have hD (u : Vec N) : D u = a • u := rfl
  have hkernel : (heatKernel t : Vec N → ℝ) = fun u => c * heatGaussian (D u) := by
    funext u
    rfl
  have hgrad (u : Vec N) :
      fderiv ℝ (heatKernel t) u = (c * a) • fderiv ℝ heatGaussian (a • u) := by
    have hchain := (heatGaussian_hasFDerivAt_inner (D u)).comp u D.hasFDerivAt
    have hscaled := (hchain.const_mul c).fderiv
    change fderiv ℝ (fun z : Vec N => c * heatGaussian (D z)) u = _ at hscaled
    rw [hkernel, hscaled]
    ext w
    simp only [smul_apply, ContinuousLinearMap.comp_apply, hD,
      map_smul, smul_eq_mul, (heatGaussian_hasFDerivAt_inner (a • u)).fderiv]
    ring
  have hzero : (∫ u : Vec N, fderiv ℝ (heatKernel t) u v) = 0 := by
    simp_rw [hgrad, smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_comp_smul_of_nonneg (μ := (volume : Measure (Vec N)))
      (f := fun u : Vec N => fderiv ℝ heatGaussian u v) (R := a) (hR := ha.le),
      integral_heatGaussian_gradient_eq_zero v, smul_zero, mul_zero]
  let g (u : Vec N) : ℝ := Real.exp (-(a ^ 2 / 4) * ‖u‖ ^ 2)
  let B : ℝ := c * a ^ 2 * (-(1 : ℝ) / 2)
  have hG (u : Vec N) : heatGaussian (a • u) = g u := by
    change Real.exp (-(‖a • u‖ ^ 2) / 4) = Real.exp (-(a ^ 2 / 4) * ‖u‖ ^ 2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    congr 1
    ring
  have hformula (u : Vec N) :
      fderiv ℝ (heatKernel t) u = (B * g u) • innerSL ℝ u := by
    rw [hgrad, (heatGaussian_hasFDerivAt_inner (a • u)).fderiv, map_smul, hG]
    simp only [smul_smul]
    congr 1
    dsimp only [B]
    ring
  have hκ : Integrable (fun u : Vec N => fderiv ℝ (heatKernel t) u v) := by
    have hlinear : Integrable (fun u : Vec N => ⟪v, u⟫ * g u) := by
      change Integrable (fun u : Vec N => (innerSL ℝ v) u * g u)
      simpa only [Real.rpow_zero, mul_one, g] using
        integrable_gaussian_temperate_moment (volume : Measure (Vec N))
          (a := a ^ 2 / 4) (by positivity) (s := 0) le_rfl
          (innerSL ℝ v : Vec N → ℝ) (innerSL ℝ v).hasTemperateGrowth
    have heq : (fun u : Vec N => fderiv ℝ (heatKernel t) u v) =
        fun u => B * (⟪v, u⟫ * g u) := by
      funext u
      rw [hformula, smul_apply, smul_eq_mul]
      change (B * g u) * ⟪u, v⟫ = B * (⟪v, u⟫ * g u)
      rw [real_inner_comm u v]
      ring
    rw [heq]
    exact hlinear.const_mul B
  refine ⟨?_, hκ, hzero⟩
  have hg : Continuous g := by
    dsimp only [g]
    fun_prop
  have hgrad_cont : Continuous (fun u : Vec N => fderiv ℝ (heatKernel t) u) := by
    simp_rw [hformula]
    exact (continuous_const.mul hg).smul (innerSL ℝ).continuous
  have hmoment : Integrable (fun u : Vec N => g u * ‖u‖ ^ (s + 1)) := by
    simpa only [one_mul, g] using
      integrable_gaussian_temperate_moment (volume : Measure (Vec N))
        (a := a ^ 2 / 4) (by positivity) (s := s + 1) (by positivity)
        (fun _ => 1) (Function.HasTemperateGrowth.const 1)
  have hweight : Continuous (fun u : Vec N => ‖u‖ ^ s) :=
    continuous_norm.rpow_const (fun _ => Or.inr hs)
  apply (hmoment.const_mul |B|).mono'
    ((hgrad_cont.norm.mul hweight).aestronglyMeasurable)
  refine Filter.Eventually.of_forall fun u => ?_
  have hg_nonneg : 0 ≤ g u := (Real.exp_pos _).le
  have hop : ‖innerSL ℝ u‖ ≤ ‖u‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun w => ?_
    change ‖⟪u, w⟫‖ ≤ ‖u‖ * ‖w‖
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm u w
  have hpow : ‖u‖ ^ (s + 1) = ‖u‖ ^ s * ‖u‖ := by
    by_cases hu : ‖u‖ = 0
    · rw [hu, mul_zero, Real.zero_rpow (by linarith : s + 1 ≠ 0)]
    · rw [Real.rpow_add (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)), Real.rpow_one]
  change ‖(‖fderiv ℝ (heatKernel t) u‖ * ‖u‖ ^ s : ℝ)‖ ≤
    |B| * (g u * ‖u‖ ^ (s + 1))
  have hm_nonneg : 0 ≤ ‖fderiv ℝ (heatKernel t) u‖ * ‖u‖ ^ s :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg u) _)
  rw [Real.norm_eq_abs, abs_of_nonneg hm_nonneg, hformula, norm_smul,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_nonneg]
  calc
    |B| * g u * ‖innerSL ℝ u‖ * ‖u‖ ^ s ≤ |B| * g u * ‖u‖ * ‖u‖ ^ s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop (by positivity))
        (by positivity)
    _ = |B| * (g u * ‖u‖ ^ (s + 1)) := by rw [hpow]; ring

/-- The gradient heat-kernel convolution of a Hölder function is absolutely
integrable and is bounded by the unit-time gradient moment times
`K * ‖v‖ * t ^ ((α - 1) / 2)`. -/
theorem norm_heatKernel_gradient_convolution_le_holder
    (N : ℕ) (α : ℝ≥0) (hα : 0 < α) (_hα₁ : α < 1) :
    ∃ M : ℝ≥0, ∀ {q : ℕ} {K : ℝ≥0} {F : Vec N → Vec q}, HolderWith K α F →
      ∀ {t : ℝ}, 0 < t → ∀ x v : Vec N,
        Integrable (fun u : Vec N => (fderiv ℝ (heatKernel t) u v) • F (x - u)) ∧
        ‖∫ u : Vec N, (fderiv ℝ (heatKernel t) u v) • F (x - u)‖ ≤
          (M : ℝ) * (K : ℝ) * ‖v‖ * t ^ (((α : ℝ) - 1) / 2) := by
  let J : ℝ := ∫ u : Vec N, ‖fderiv ℝ (heatKernel 1) u‖ * ‖u‖ ^ (α : ℝ)
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  refine ⟨⟨J, hJ⟩, ?_⟩
  intro q K F hF t ht x v
  rcases subsingleton_or_nontrivial (Vec N) with hsub | hnontrivial
  · have hv : v = 0 := @Subsingleton.elim _ hsub v 0
    simp [hv]
  · let _ := hnontrivial
    let κ (u : Vec N) : ℝ := fderiv ℝ (heatKernel t) u v
    let m (u : Vec N) : ℝ := ‖fderiv ℝ (heatKernel t) u‖ * ‖u‖ ^ (α : ℝ)
    let A : ℝ := (K : ℝ) * ‖v‖
    have hα₀ : 0 ≤ (α : ℝ) := α.property
    obtain ⟨hm, hκ, hzero⟩ := heatKernel_gradient_moment_and_cancellation ht hα₀ v
    have hbound (u : Vec N) :
        ‖κ u • (F (x - u) - F x)‖ ≤ A * m u := by
      have hdist : dist (x - u) x = ‖u‖ := by
        rw [dist_comm, dist_eq_norm, sub_sub_cancel]
      have hdiff := hF.dist_le (x - u) x
      rw [dist_eq_norm, hdist] at hdiff
      calc
        _ = ‖κ u‖ * ‖F (x - u) - F x‖ := norm_smul _ _
        _ ≤ (‖fderiv ℝ (heatKernel t) u‖ * ‖v‖) * ((K : ℝ) * ‖u‖ ^ (α : ℝ)) :=
          mul_le_mul ((fderiv ℝ (heatKernel t) u).le_opNorm v) hdiff
            (norm_nonneg _) (by positivity)
        _ = A * m u := by dsimp only [A, m]; ring
    have hshift : Continuous (fun u : Vec N => x - u) := continuous_const.sub continuous_id
    have hcenter_cont : Continuous (fun u : Vec N => F (x - u) - F x) :=
      ((hF.continuous hα).comp hshift).sub continuous_const
    have hmajorant : Integrable (fun u : Vec N => A * m u) := hm.const_mul A
    have hcenter : Integrable (fun u : Vec N => κ u • (F (x - u) - F x)) :=
      hmajorant.mono' (hκ.aestronglyMeasurable.smul hcenter_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall hbound)
    have hconst : Integrable (fun u : Vec N => κ u • F x) := hκ.smul_const (F x)
    have hsplit : (fun u : Vec N => κ u • F (x - u)) =
        (fun u => κ u • (F (x - u) - F x) + κ u • F x) := by
      funext u
      rw [smul_sub, sub_add_cancel]
    have hcancel : (∫ u : Vec N, κ u • F x) = 0 := by
      rw [integral_smul_const, hzero, zero_smul]
    have hscale : (∫ u : Vec N, m u) = t ^ (((α : ℝ) - 1) / 2) * J :=
      integral_norm_heatKernel_gradient_mul_rpow_eq_scaled_unit ht (α : ℝ) hα₀
    change Integrable (fun u : Vec N => κ u • F (x - u)) ∧
      ‖∫ u : Vec N, κ u • F (x - u)‖ ≤ J * (K : ℝ) * ‖v‖ * t ^ (((α : ℝ) - 1) / 2)
    refine ⟨hsplit ▸ (hcenter.add hconst), ?_⟩
    rw [hsplit, integral_add hcenter hconst, hcancel, add_zero]
    calc
      _ ≤ ∫ u : Vec N, ‖κ u • (F (x - u) - F x)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ u : Vec N, A * m u :=
        integral_mono_ae hcenter.norm hmajorant (Filter.Eventually.of_forall hbound)
      _ = J * (K : ℝ) * ‖v‖ * t ^ (((α : ℝ) - 1) / 2) := by
        rw [integral_const_mul, hscale]
        dsimp only [A]
        ring

end Schauder
