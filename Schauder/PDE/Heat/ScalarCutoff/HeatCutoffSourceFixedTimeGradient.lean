import Schauder.PDE.Heat.Convolution.BoundedSourceKernelIntegral
import Schauder.PDE.Heat.Convolution.ScalarKernelReflectionTransport
import Schauder.PDE.Heat.Kernel.HeatGradientMomentScaling
import Schauder.PDE.Heat.Convolution.HeatGradientConvolution

namespace Schauder

open MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace

private theorem heatGaussian_hasFDerivAt_for_cutoffSource {d : ℕ} (u : Vec d) :
    HasFDerivAt (heatGaussian : Vec d → ℝ)
      ((-(1 : ℝ) / 2 * heatGaussian u) • innerSL ℝ u) u := by
  have h := ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (-(1 : ℝ) / 4)).exp
  have harg (z : Vec d) : (-(1 : ℝ) / 4) * ‖z‖ ^ 2 = -(‖z‖ ^ 2) / 4 := by
    ring
  have hcoeff (e : ℝ) : e * ((-(1 : ℝ) / 4) * 2) = -(1 : ℝ) / 2 * e := by
    ring
  change HasFDerivAt (fun z : Vec d => Real.exp (-(‖z‖ ^ 2) / 4))
    ((-(1 : ℝ) / 2 * Real.exp (-(‖u‖ ^ 2) / 4)) • innerSL ℝ u) u
  simpa only [harg, two_nsmul, ← two_smul ℝ, smul_smul, hcoeff] using h

private theorem heatKernel_gradient_continuous_and_integrable_norm_for_cutoffSource
    {d : ℕ} [Nontrivial (Vec d)] {t : ℝ} (ht : 0 < t) :
    Continuous (fun u : Vec d => fderiv ℝ (heatKernel t) u) ∧
      Integrable (fun u : Vec d => ‖fderiv ℝ (heatKernel t) u‖) := by
  let a : ℝ := (Real.sqrt t)⁻¹
  let c : ℝ := ((Real.sqrt t) ^ d * ∫ u : Vec d, heatGaussian u)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.2 ht)
  let D : Vec d →L[ℝ] Vec d := a • ContinuousLinearMap.id ℝ (Vec d)
  have hD (u : Vec d) : D u = a • u := rfl
  have hkernel : (heatKernel t : Vec d → ℝ) = fun u => c * heatGaussian (D u) := by
    rfl
  have hgrad (u : Vec d) :
      fderiv ℝ (heatKernel t) u = (c * a) • fderiv ℝ heatGaussian (a • u) := by
    have hchain := (heatGaussian_hasFDerivAt_for_cutoffSource (D u)).comp u D.hasFDerivAt
    have hscaled := (hchain.const_mul c).fderiv
    change fderiv ℝ (fun z : Vec d => c * heatGaussian (D z)) u = _ at hscaled
    rw [hkernel, hscaled]
    ext w
    simp only [smul_apply, ContinuousLinearMap.comp_apply, hD, map_smul, smul_eq_mul,
      (heatGaussian_hasFDerivAt_for_cutoffSource (a • u)).fderiv]
    ring
  let g (u : Vec d) : ℝ := Real.exp (-(a ^ 2 / 4) * ‖u‖ ^ 2)
  let B : ℝ := c * a ^ 2 * (-(1 : ℝ) / 2)
  have hG (u : Vec d) : heatGaussian (a • u) = g u := by
    change Real.exp (-(‖a • u‖ ^ 2) / 4) = Real.exp (-(a ^ 2 / 4) * ‖u‖ ^ 2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    congr 1
    ring
  have hformula (u : Vec d) :
      fderiv ℝ (heatKernel t) u = (B * g u) • innerSL ℝ u := by
    rw [hgrad, (heatGaussian_hasFDerivAt_for_cutoffSource (a • u)).fderiv, map_smul, hG]
    simp only [smul_smul]
    congr 1
    dsimp only [B]
    ring
  have hg : Continuous g := by
    dsimp only [g]
    fun_prop
  have hcont : Continuous (fun u : Vec d => fderiv ℝ (heatKernel t) u) := by
    simp_rw [hformula]
    exact (continuous_const.mul hg).smul (innerSL ℝ).continuous
  have hmoment : Integrable (fun u : Vec d => g u * ‖u‖) := by
    simpa only [one_mul, Real.rpow_one, g] using
      integrable_gaussian_temperate_moment (volume : Measure (Vec d))
        (a := a ^ 2 / 4) (by positivity) (s := 1) zero_le_one
        (fun _ => 1) (Function.HasTemperateGrowth.const 1)
  refine ⟨hcont, (hmoment.const_mul |B|).mono' hcont.norm.aestronglyMeasurable ?_⟩
  refine Filter.Eventually.of_forall fun u => ?_
  have hg₀ : 0 ≤ g u := (Real.exp_pos _).le
  have hop : ‖innerSL ℝ u‖ ≤ ‖u‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun w => ?_
    change ‖⟪u, w⟫‖ ≤ ‖u‖ * ‖w‖
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm u w
  change ‖‖fderiv ℝ (heatKernel t) u‖‖ ≤ |B| * (g u * ‖u‖)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hformula, norm_smul,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hg₀, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hop hg₀) (abs_nonneg B)

private theorem integrable_and_integral_norm_heatKernel_directional_le
    {d : ℕ} [Nontrivial (Vec d)] {t : ℝ} (ht : 0 < t) (v : Vec d) :
    Integrable (fun q : Vec d => fderiv ℝ (heatKernel t) q v) ∧
      (∫ q : Vec d, ‖fderiv ℝ (heatKernel t) q v‖) ≤
        ‖v‖ * (∫ q : Vec d, ‖fderiv ℝ (heatKernel t) q‖) := by
  obtain ⟨hcont, hnorm⟩ :=
    heatKernel_gradient_continuous_and_integrable_norm_for_cutoffSource (d := d) ht
  have hdir : Continuous (fun q : Vec d => fderiv ℝ (heatKernel t) q v) :=
    hcont.clm_apply continuous_const
  have hbound : ∀ᵐ q : Vec d ∂volume,
      ‖fderiv ℝ (heatKernel t) q v‖ ≤ ‖v‖ * ‖fderiv ℝ (heatKernel t) q‖ :=
    Filter.Eventually.of_forall fun q => by
      rw [mul_comm ‖v‖]
      exact (fderiv ℝ (heatKernel t) q).le_opNorm v
  have hmajorant := hnorm.const_mul ‖v‖
  have hκ := hmajorant.mono' hdir.aestronglyMeasurable hbound
  refine ⟨hκ, ?_⟩
  calc
    _ ≤ ∫ q : Vec d, ‖v‖ * ‖fderiv ℝ (heatKernel t) q‖ :=
      integral_mono_ae hκ.norm hmajorant hbound
    _ = _ := by rw [integral_const_mul]

/-- The directional gradient kernel against an almost-everywhere bounded source
is integrable at each positive time, with an inverse square-root time bound. -/
theorem integrable_and_norm_heatGradient_cutoffSource_fixedTime
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {S : EuclideanSpace ℝ (Fin d) → V} {M : ℝ}
    (hS : AEStronglyMeasurable S volume) (hM : ∀ᵐ w ∂volume, ‖S w‖ ≤ M)
    (hM₀ : 0 ≤ M) {t : ℝ} (ht : 0 < t) (x v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w => fderiv ℝ (heatKernel t) (x - w) v • S w) ∧
      ‖∫ w, fderiv ℝ (heatKernel t) (x - w) v • S w‖ ≤
        M * ‖v‖ * (Real.sqrt t)⁻¹ *
          (∫ q : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (heatKernel 1) q‖) := by
  rcases subsingleton_or_nontrivial (Vec d) with hsub | hnontrivial
  · have hv : v = 0 := @Subsingleton.elim (Vec d) hsub v 0
    simp [hv]
  · let _ := hnontrivial
    let κ (q : Vec d) : ℝ := fderiv ℝ (heatKernel t) q v
    obtain ⟨hκ, hmass⟩ := integrable_and_integral_norm_heatKernel_directional_le ht v
    obtain ⟨hreflected, hreflect_norm⟩ :=
      integrable_reflected_scalarKernel_and_integral_norm (volume : Measure (Vec d)) x κ hκ
    obtain ⟨hint, hestimate⟩ :=
      integrable_and_norm_integral_smul_le_of_ae_bound hreflected hS hM
    have htime : t ^ (-(1 : ℝ) / 2) = (Real.sqrt t)⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
    have hscale : (∫ q : Vec d, ‖fderiv ℝ (heatKernel t) q‖) =
        (Real.sqrt t)⁻¹ * (∫ q : Vec d, ‖fderiv ℝ (heatKernel 1) q‖) := by
      simpa only [Real.rpow_zero, mul_one, zero_sub, htime] using
        integral_norm_heatKernel_gradient_mul_rpow_eq_scaled_unit (N := d) ht 0 le_rfl
    refine ⟨hint, ?_⟩
    calc
      _ ≤ (∫ w : Vec d, ‖κ (x - w)‖) * M := hestimate
      _ = (∫ q : Vec d, ‖κ q‖) * M := by rw [hreflect_norm]
      _ ≤ (‖v‖ * (∫ q : Vec d, ‖fderiv ℝ (heatKernel t) q‖)) * M :=
        mul_le_mul_of_nonneg_right hmass hM₀
      _ = _ := by rw [hscale]; ring

end Schauder
