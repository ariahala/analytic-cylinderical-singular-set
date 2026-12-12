import Schauder.PDE.Heat.Divergence.HeatDivergenceShortTimeIncrement
import Schauder.PDE.Heat.Hessian.HeatHessianMomentScaling
import Schauder.PDE.Heat.Hessian.HeatHessianCancellation
import Schauder.PDE.Heat.Convolution.HolderKernelCancellation

namespace Schauder

open Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal

private theorem singlePoint_gaussian_contDiff (d : ℕ) :
    ContDiff ℝ 2 (heatGaussian : Vec d → ℝ) := by
  have hsq : ContDiff ℝ 2 (fun z : Vec d => ‖z‖ ^ 2) := contDiff_id.norm_sq ℝ
  have harg : ContDiff ℝ 2 (fun z : Vec d => -(‖z‖ ^ 2) / 4) := by
    simp only [div_eq_mul_inv]
    exact hsq.neg.mul contDiff_const
  exact Real.contDiff_exp.comp harg

private theorem singlePoint_gaussian_hessian_apply {d : ℕ} (w a b : Vec d) :
    (fderiv ℝ (fderiv ℝ heatGaussian) w a) b =
      fderiv ℝ (fun z : Vec d => fderiv ℝ heatGaussian z b) w a := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (heatGaussian : Vec d → ℝ)) :=
    (singlePoint_gaussian_contDiff d).fderiv_right (by norm_num)
  have h := ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp w
    (hD.differentiable (by norm_num) w).hasFDerivAt).fderiv
  exact (congrArg (fun T : Vec d →L[ℝ] ℝ => T a) h).symm

private theorem singlePoint_unit_hessian {d : ℕ} (w a b : Vec d) :
    (fderiv ℝ (fderiv ℝ (heatKernel 1)) w a) b =
      (∫ z : Vec d, heatGaussian z)⁻¹ * (fderiv ℝ (fderiv ℝ heatGaussian) w a) b := by
  let c : ℝ := (∫ z : Vec d, heatGaussian z)⁻¹
  have hK : (heatKernel 1 : Vec d → ℝ) = fun z => c * heatGaussian z := by
    funext z
    simp only [heatKernel, c, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul]
  have hG : Differentiable ℝ (heatGaussian : Vec d → ℝ) :=
    (singlePoint_gaussian_contDiff d).differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ (heatGaussian : Vec d → ℝ)) :=
    ((singlePoint_gaussian_contDiff d).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable (by norm_num)
  have hfirst : fderiv ℝ (heatKernel 1 : Vec d → ℝ) =
      fun z => c • fderiv ℝ heatGaussian z := by
    rw [hK]
    funext z
    exact ((hG z).hasFDerivAt.const_mul c).fderiv
  have hw : HasFDerivAt (fun z : Vec d => c • fderiv ℝ heatGaussian z)
      (c • fderiv ℝ (fderiv ℝ (heatGaussian : Vec d → ℝ)) w) w :=
    (hD w).hasFDerivAt.const_smul c
  rw [hfirst, hw.fderiv]
  simp only [smul_apply, smul_eq_mul, c]

private theorem singlePoint_integrable_hessian_moment {d : ℕ} {t s : ℝ}
    (ht : 0 < t) (hs : 0 ≤ s) (a b : Vec d) :
    Integrable (fun w : Vec d =>
      (fderiv ℝ (fderiv ℝ (heatKernel t)) w a) b * ‖w‖ ^ s) := by
  let G : Vec d → ℝ := fun w =>
    (fderiv ℝ (fderiv ℝ heatGaussian) w a) b * ‖w‖ ^ s
  let U : Vec d → ℝ := fun w =>
    (fderiv ℝ (fderiv ℝ (heatKernel 1)) w a) b * ‖w‖ ^ s
  have hG : Integrable G := by
    rcases subsingleton_or_nontrivial (Vec d) with h | h
    · letI := h
      simp [G, show b = 0 from Subsingleton.elim b 0]
    · letI := h
      simpa only [G, singlePoint_gaussian_hessian_apply] using
        integrable_heatGaussian_hessian_moment (s := s) hs b a
  let c : ℝ := (∫ w : Vec d, heatGaussian w)⁻¹
  have hUeq : U = fun w => c * G w := by
    funext w
    dsimp only [U, G, c]
    rw [singlePoint_unit_hessian, mul_assoc]
  have hU : Integrable U := by
    rw [hUeq]
    exact hG.const_mul c
  let r : ℝ := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.2 ht
  have hρ : 0 < r⁻¹ := inv_pos.mpr hr
  have hdil : Integrable (fun w : Vec d => U (r⁻¹ • w)) := by
    first
    | rw [integrable_comp_smul_iff] <;> assumption
    | exact (integrable_comp_smul_iff (μ := volume) hρ.ne').2 hU
    | exact (integrable_comp_smul_iff (μ := volume) U hρ.ne').2 hU
    | exact (integrable_comp_smul_iff (μ := volume) (f := U) hρ.ne').2 hU
    | exact (integrable_comp_smul_iff (μ := volume) U r⁻¹ hρ.ne').2 hU
    | exact (Measure.integrable_comp_smul_iff (μ := volume) U hρ.ne').2 hU
  have hweight (w : Vec d) : ‖w‖ ^ s = r ^ s * ‖r⁻¹ • w‖ ^ s := by
    calc
      ‖w‖ ^ s = ‖r • (r⁻¹ • w)‖ ^ s := by
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      _ = r ^ s * ‖r⁻¹ • w‖ ^ s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
          Real.mul_rpow hr.le (norm_nonneg _)]
  have hscale (w : Vec d) :
      (fderiv ℝ (fderiv ℝ (heatKernel t)) w a) b * ‖w‖ ^ s =
        (r⁻¹ ^ d * t⁻¹ * r ^ s) * U (r⁻¹ • w) := by
    rw [fderiv_fderiv_heatKernel_eq_scaled_unit ht, hweight w]
    dsimp only [U, r]
    ring
  simp_rw [hscale]
  exact hdil.const_mul (r⁻¹ ^ d * t⁻¹ * r ^ s)

/-- At positive time, the heat Hessian convolution at a single point is
bounded by the Hölder constant times the scaled unit-time directional moment. -/
theorem norm_heatHessian_convolution_le_singlePointMoment
    (d q : ℕ) (α : ℝ≥0) (hα : 0 < α) (_hα₁ : α < 1)
    (t : ℝ) (ht : 0 < t) (x a b : Vec d) (L : ℝ≥0) (A : Vec d → Vec q)
    (hA_bdd : ∃ B : ℝ, ∀ y, ‖A y‖ ≤ B) (hA : HolderWith L α A) :
    ‖∫ y : Vec d, (fderiv ℝ (fderiv ℝ (heatKernel t)) (x - y) a) b • A y‖ ≤
      (L : ℝ) * (∫ w : Vec d, ‖(fderiv ℝ (fderiv ℝ (heatKernel 1)) w a) b‖ *
        Real.rpow ‖w‖ (α : ℝ)) * Real.rpow t ((α : ℝ) / 2 - 1) := by
  let H : ℝ → Vec d → ℝ := fun s w => (fderiv ℝ (fderiv ℝ (heatKernel s)) w a) b
  let m : ℝ → Vec d → ℝ := fun s w => ‖H s w‖ * ‖w‖ ^ (α : ℝ)
  let M : ℝ := ∫ w : Vec d, m 1 w
  let F : Vec d → Vec q := fun y => H t (x - y) • A y
  let G : Vec d → Vec q := fun w => H t w • A (x - w)
  change ‖∫ y : Vec d, F y‖ ≤ (L : ℝ) * M * t ^ ((α : ℝ) / 2 - 1)
  have hH : Integrable (H t) := by
    simpa only [H, Real.rpow_zero, mul_one] using
      singlePoint_integrable_hessian_moment (s := 0) ht le_rfl a b
  have hm : Integrable (m t) := by
    have hi : Integrable (fun w : Vec d => H t w * ‖w‖ ^ (α : ℝ)) :=
      singlePoint_integrable_hessian_moment ht α.coe_nonneg a b
    have heq : (fun w : Vec d => ‖H t w * ‖w‖ ^ (α : ℝ)‖) = m t := by
      funext w
      dsimp only [m]
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
    rw [← heq]
    exact hi.norm
  obtain ⟨B, hB⟩ := hA_bdd
  have hshift : Continuous (fun w : Vec d => x - w) :=
    continuous_const.sub continuous_id
  have hG : Integrable G := by
    refine (hH.norm.const_mul B).mono'
      (hH.aestronglyMeasurable.smul
        ((hA.continuous hα).comp hshift).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun w => ?_
    change ‖H t w • A (x - w)‖ ≤ B * ‖H t w‖
    rw [norm_smul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB (x - w)) (norm_nonneg _)
  have hF : F = fun y => G (x - y) := by
    funext y
    change H t (x - y) • A y = H t (x - y) • A (x - (x - y))
    rw [show x - (x - y) = y by abel]
  have hcenter : (∫ y : Vec d, F y) = ∫ w : Vec d, G w := by
    rw [hF]
    first
    | have hmp : MeasurePreserving (fun y : Vec d => x - y) volume volume :=
        measurePreserving_sub_left (volume : Measure (Vec d)) x
      have hGmap : AEStronglyMeasurable G
          (Measure.map (fun y : Vec d => x - y) volume) := by
        rw [hmp.map_eq]
        exact hG.aestronglyMeasurable
      rw [← integral_map hmp.measurable.aemeasurable hGmap, hmp.map_eq]
    | rw [integral_sub_left_eq_self]
    | rw [integral_sub_right_eq_self]
  have hzero : (∫ w : Vec d, H t w) = 0 :=
    integral_heatKernel_hessian_apply_eq_zero ht a b
  have habs : Integrable (fun w : Vec d => |H t w| * ‖w‖ ^ (α : ℝ)) := by
    simpa only [m, Real.norm_eq_abs] using hm
  -- The Hölder-moment lemma uses hzero to subtract A x from the integrand.
  have hbound : ‖∫ w : Vec d, G w‖ ≤ (L : ℝ) * ∫ w : Vec d, m t w := by
    simpa only [G, m, one_smul, Real.one_rpow, mul_one, Real.norm_eq_abs] using
      norm_integral_sub_smul_le_holder_moment hα hA hH hzero habs 1 zero_le_one x
  have hscale : (∫ w : Vec d, m t w) = t ^ ((α : ℝ) / 2 - 1) * M :=
    integral_norm_heatKernel_hessian_mul_rpow_eq_scaled_unit ht α a b
  calc
    ‖∫ y : Vec d, F y‖ = ‖∫ w : Vec d, G w‖ := by rw [hcenter]
    _ ≤ (L : ℝ) * (∫ w : Vec d, m t w) := hbound
    _ = (L : ℝ) * M * t ^ ((α : ℝ) / 2 - 1) := by rw [hscale]; ring

end Schauder
