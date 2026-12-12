import Schauder.PDE.Heat.Kernel.GaussianCancellation
import Schauder.PDE.Heat.Convolution.HolderKernelCancellation

namespace Schauder

open Filter MeasureTheory
open scoped NNReal RealInnerProductSpace

section Nontrivial

variable {N : ℕ} [Nontrivial (Vec N)]

omit [Nontrivial (Vec N)] in
private theorem unitGaussian_eq_exp (y : Vec N) :
    heatGaussian y = Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
  unfold heatGaussian
  congr 1
  ring

private noncomputable def unitGaussianProfile (s : ℝ) (y : Vec N) : ℝ :=
  heatGaussian y * (‖y‖ ^ 2 / 4 + 1 / 2) * ‖y‖ ^ s

omit [Nontrivial (Vec N)] in
private theorem unitGaussianProfile_nonneg (s : ℝ) (y : Vec N) :
    0 ≤ unitGaussianProfile s y := by
  rw [unitGaussianProfile, unitGaussian_eq_exp]
  positivity

private theorem integrable_unitGaussianProfile {s : ℝ} (hs : 0 ≤ s) :
    Integrable (unitGaussianProfile s : Vec N → ℝ) := by
  have moment (t : ℝ) (ht : 0 ≤ t) :
      Integrable (fun y : Vec N => heatGaussian y * ‖y‖ ^ t) := by
    simpa only [unitGaussian_eq_exp, one_mul] using
      integrable_gaussian_temperate_moment (volume : Measure (Vec N))
        (a := (1 / 4 : ℝ)) (by norm_num) ht
        (fun _ => 1) (Function.HasTemperateGrowth.const 1)
  have hsplit : (unitGaussianProfile s : Vec N → ℝ) =
      fun y => (1 / 4 : ℝ) * (heatGaussian y * ‖y‖ ^ (s + 2)) +
        (1 / 2 : ℝ) * (heatGaussian y * ‖y‖ ^ s) := by
    funext y
    unfold unitGaussianProfile
    by_cases hy : ‖y‖ = 0
    · have ht : s + 2 ≠ 0 := by linarith only [hs]
      simp [hy, Real.zero_rpow ht]
      ring
    · have hy' : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
      rw [Real.rpow_add hy', Real.rpow_two]
      ring
  rw [hsplit]
  exact ((moment (s + 2) (by positivity)).const_mul _).add
    ((moment s hs).const_mul _)

omit [Nontrivial (Vec N)] in
private theorem unitGaussian_hessian_eval (y u v : Vec N) :
    (fderiv ℝ (fderiv ℝ heatGaussian) y u) v =
      fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z v) y u := by
  have hsq : ContDiff ℝ 2 (fun z : Vec N => ‖z‖ ^ 2) :=
    contDiff_id.norm_sq ℝ
  have hG : ContDiff ℝ 2 (heatGaussian : Vec N → ℝ) := by
    have hEq : (heatGaussian : Vec N → ℝ) =
        fun z => Real.exp (-(1 / 4 : ℝ) * ‖z‖ ^ 2) :=
      funext unitGaussian_eq_exp
    have harg : ContDiff ℝ 2 (fun z : Vec N => -(1 / 4 : ℝ) * ‖z‖ ^ 2) :=
      contDiff_const.mul hsq
    rw [hEq]
    exact Real.contDiff_exp.comp harg
  have hD : ContDiff ℝ 1 (fderiv ℝ (heatGaussian : Vec N → ℝ)) :=
    hG.fderiv_right (by norm_num)
  have h := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y
    (hD.differentiable (by norm_num) y).hasFDerivAt).fderiv
  exact (congrArg (fun L : Vec N →L[ℝ] ℝ => L u) h).symm

omit [Nontrivial (Vec N)] in
private theorem norm_unitGaussian_hessian_le (y u v : Vec N) :
    ‖fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z v) y u‖ ≤
      ‖u‖ * ‖v‖ * (heatGaussian y * (‖y‖ ^ 2 / 4 + 1 / 2)) := by
  let a : ℝ := @inner ℝ (Vec N) _ y v * @inner ℝ (Vec N) _ y u / 4
  let b : ℝ := @inner ℝ (Vec N) _ v u / 2
  have hformula :
      fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z v) y u =
        (a - b) * heatGaussian y := by
    simp only [fderiv_fderiv_heatGaussian_apply, a, b, real_inner_comm]
  have hG : 0 ≤ heatGaussian y := by
    rw [unitGaussian_eq_exp]
    positivity
  have ha : |a| ≤ (‖y‖ * ‖v‖ * (‖y‖ * ‖u‖)) / 4 := by
    dsimp only [a]
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (abs_real_inner_le_norm y v) (abs_real_inner_le_norm y u)
        (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by norm_num)
  have hb : |b| ≤ ‖v‖ * ‖u‖ / 2 := by
    dsimp only [b]
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm v u) (by norm_num)
  rw [hformula, Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
  calc
    |a - b| * heatGaussian y ≤ (|a| + |b|) * heatGaussian y :=
      mul_le_mul_of_nonneg_right
        (by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b) hG
    _ ≤ (_ + _) * heatGaussian y := mul_le_mul_of_nonneg_right (add_le_add ha hb) hG
    _ = _ := by ring

end Nontrivial

/-- The unit Gaussian Hessian convolution is bounded by the Hölder seminorm,
with a constant independent of the target dimension and the two directions. -/
theorem norm_unitGaussian_hessian_convolution_le_holder (N : ℕ) (α : ℝ≥0)
    (hα : 0 < α) (_hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (M : ℕ) (K : ℝ≥0) (F : Vec N → Vec M),
      (∃ B : ℝ, ∀ y, ‖F y‖ ≤ B) → HolderWith K α F → ∀ x u v : Vec N,
        ‖∫ y : Vec N, (fderiv ℝ (fderiv ℝ heatGaussian) y u) v • F (x - y)‖ ≤
          (C : ℝ) * (K : ℝ) * ‖u‖ * ‖v‖ := by
  rcases subsingleton_or_nontrivial (Vec N) with hN | hN
  · let _ : Subsingleton (Vec N) := hN
    refine ⟨0, ?_⟩
    intro M K F hB hF x u v
    simp [show v = 0 from Subsingleton.elim _ _]
  let _ : Nontrivial (Vec N) := hN
  have hp : Integrable (unitGaussianProfile (α : ℝ) : Vec N → ℝ) :=
    integrable_unitGaussianProfile (by positivity)
  let C : ℝ≥0 := ⟨∫ y : Vec N, unitGaussianProfile (α : ℝ) y,
    integral_nonneg (unitGaussianProfile_nonneg (α : ℝ))⟩
  refine ⟨C, ?_⟩
  intro M K F hB hF x u v
  obtain ⟨B, hB⟩ := hB
  let κ (y : Vec N) := fderiv ℝ (fun z : Vec N => fderiv ℝ heatGaussian z v) y u
  simp_rw [unitGaussian_hessian_eval]
  change ‖∫ y, κ y • F (x - y)‖ ≤ _
  have hκ : Integrable κ := by
    simpa only [κ, Real.rpow_zero, mul_one] using
      integrable_heatGaussian_hessian_moment (s := 0) le_rfl v u
  have hcont : Continuous (fun y : Vec N => F (x - y)) :=
    (hF.continuous hα).comp (continuous_const.sub continuous_id)
  have h0 : Integrable (unitGaussianProfile 0 : Vec N → ℝ) :=
    integrable_unitGaussianProfile le_rfl
  have hB₀ : 0 ≤ B := (norm_nonneg (F x)).trans (hB x)
  have hunc : Integrable (fun y => κ y • F (x - y)) := by
    refine (h0.const_mul (B * ‖u‖ * ‖v‖)).mono'
      (hκ.aestronglyMeasurable.smul hcont.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y => ?_
    rw [norm_smul]
    calc
      ‖κ y‖ * ‖F (x - y)‖ ≤ ‖κ y‖ * B :=
        mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
      _ ≤ (‖u‖ * ‖v‖ * (heatGaussian y * (‖y‖ ^ 2 / 4 + 1 / 2))) * B :=
        mul_le_mul_of_nonneg_right (norm_unitGaussian_hessian_le y u v) hB₀
      _ = _ := by simp only [unitGaussianProfile, Real.rpow_zero, mul_one]; ring
  let A : ℝ := (K : ℝ) * ‖u‖ * ‖v‖
  have hbound (y : Vec N) :
      ‖κ y • (F (x - y) - F x)‖ ≤ A * unitGaussianProfile (α : ℝ) y := by
    have hdist : dist (x - y) x = ‖y‖ := by
      rw [dist_comm, dist_eq_norm, sub_sub_cancel]
    have hy := hF.dist_le (x - y) x
    rw [dist_eq_norm, hdist] at hy
    rw [norm_smul]
    calc
      _ ≤ (‖u‖ * ‖v‖ * (heatGaussian y * (‖y‖ ^ 2 / 4 + 1 / 2))) *
          ((K : ℝ) * ‖y‖ ^ (α : ℝ)) :=
        mul_le_mul (norm_unitGaussian_hessian_le y u v) hy (norm_nonneg _) (by
          rw [unitGaussian_eq_exp]
          positivity)
      _ = _ := by unfold A unitGaussianProfile; ring
  have hmaj := hp.const_mul A
  have hcenter : Integrable (fun y => κ y • (F (x - y) - F x)) :=
    hmaj.mono'
      (hκ.aestronglyMeasurable.smul (hcont.sub continuous_const).aestronglyMeasurable)
      (Eventually.of_forall hbound)
  have hcancel : (∫ y, κ y • F x) = 0 := by
    rw [integral_smul_const, show (∫ y, κ y) = 0 from
      integral_heatGaussian_hessian_eq_zero v u, zero_smul]
  have heq : (∫ y, κ y • (F (x - y) - F x)) = ∫ y, κ y • F (x - y) := by
    simp only [smul_sub, integral_sub hunc (hκ.smul_const (F x)), hcancel, sub_zero]
  rw [← heq]
  calc
    _ ≤ ∫ y, ‖κ y • (F (x - y) - F x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, A * unitGaussianProfile (α : ℝ) y :=
      integral_mono_ae hcenter.norm hmaj (Eventually.of_forall hbound)
    _ = A * (C : ℝ) := by rw [integral_const_mul]; rfl
    _ = _ := by dsimp only [A]; ring

end Schauder
