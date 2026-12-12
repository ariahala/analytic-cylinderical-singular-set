import Schauder.PDE.Heat.Kernel.HeatKernelScaling
import Schauder.PDE.Heat.Kernel.GaussianMoment
import Schauder.PDE.Heat.Convolution.HolderKernelCancellation

namespace Schauder

open Filter MeasureTheory
open scoped NNReal

private theorem integrable_initialTrace_gaussian_moment {N : ℕ} {t s : ℝ}
    (ht : 0 < t) (hs : 0 ≤ s) :
    Integrable (fun u : Vec N => Real.exp (-(‖u‖ ^ (2 : ℕ)) / (4 * t)) * ‖u‖ ^ s) := by
  by_cases hN : N = 0
  · subst N
    have hz (u : Vec 0) : u = 0 := by
      ext i
      exact Fin.elim0 i
    have huniv : (Set.univ : Set (Vec 0)) = {0} := by
      ext u
      simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
      exact hz u
    have hc : IsCompact (Set.univ : Set (Vec 0)) := huniv.symm ▸ isCompact_singleton
    letI : IsFiniteMeasure (volume : Measure (Vec 0)) := ⟨hc.measure_lt_top⟩
    refine (integrable_const
      (Real.exp (-(‖(0 : Vec 0)‖ ^ (2 : ℕ)) / (4 * t)) * ‖(0 : Vec 0)‖ ^ s)).congr
      (Eventually.of_forall fun u => ?_)
    rw [hz u]
  · letI : NeZero N := ⟨hN⟩
    refine (integrable_gaussian_radial_moment (volume : Measure (Vec N))
      (a := (4 * t)⁻¹) (by positivity) hs).congr (Eventually.of_forall fun u => ?_)
    have he : -(4 * t)⁻¹ * ‖u‖ ^ (2 : ℕ) = -(‖u‖ ^ (2 : ℕ)) / (4 * t) := by ring
    change ‖u‖ ^ s * Real.exp (-(4 * t)⁻¹ * ‖u‖ ^ (2 : ℕ)) = _
    rw [he, mul_comm]

/-- A normalized heat-kernel average approaches the initial datum at the rate
given by its Hölder constant and the unit-kernel Hölder moment. -/
theorem norm_heatKernel_convolution_sub_le_initial_moment {N M : ℕ} {α K : ℝ≥0}
    (hα : 0 < α) (_hα₁ : α < 1) {F : Vec N → Vec M} (hF : HolderWith K α F)
    (x : Vec N) {t : ℝ} (ht : 0 < t) :
    ‖(∫ u : Vec N, heatKernel t u • F (x - u)) - F x‖ ≤
      (K : ℝ) * (Real.sqrt t) ^ (α : ℝ) *
        (∫ u : Vec N, heatKernel 1 u * ‖u‖ ^ (α : ℝ)) := by
  let I : ℝ := ∫ u : Vec N, heatGaussian u
  have hG (u : Vec N) :
      heatGaussian u = Real.exp (-(‖u‖ ^ (2 : ℕ)) / (4 * 1)) := by
    simpa only [Real.sqrt_one, inv_one, one_smul] using
      heatGaussian_inv_sqrt_smul (by norm_num : (0 : ℝ) < 1) u
  have hGint : Integrable (heatGaussian (N := N)) := by
    refine (integrable_initialTrace_gaussian_moment (N := N) (t := 1) (s := 0)
      (by norm_num) le_rfl).congr (Eventually.of_forall fun u => ?_)
    change Real.exp (-(‖u‖ ^ (2 : ℕ)) / (4 * 1)) * ‖u‖ ^ (0 : ℝ) = heatGaussian u
    rw [Real.rpow_zero, mul_one, hG u]
  have hGpos (u : Vec N) : 0 < heatGaussian u := hG u ▸ Real.exp_pos _
  have hsupport : Function.support (heatGaussian (N := N)) = Set.univ :=
    Set.eq_univ_of_forall fun u => (hGpos u).ne'
  have hI : 0 < I := by
    change 0 < ∫ u : Vec N, heatGaussian u
    rw [integral_pos_iff_support_of_nonneg (fun u => (hGpos u).le) hGint, hsupport]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  have hprofile {b : ℝ} (hb : 0 < b) (u : Vec N) :
      heatKernel b u = ((Real.sqrt b) ^ N * I)⁻¹ *
        Real.exp (-(‖u‖ ^ (2 : ℕ)) / (4 * b)) := by
    change ((Real.sqrt b) ^ N * I)⁻¹ * heatGaussian ((Real.sqrt b)⁻¹ • u) = _
    rw [heatGaussian_inv_sqrt_smul hb u]
  have hnonneg {b : ℝ} (hb : 0 < b) (u : Vec N) : 0 ≤ heatKernel b u := by
    rw [hprofile hb u]
    positivity
  have hmom {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) :
      Integrable (fun u : Vec N => heatKernel b u * ‖u‖ ^ s) := by
    refine ((integrable_initialTrace_gaussian_moment hb hs).const_mul
      (((Real.sqrt b) ^ N * I)⁻¹)).congr (Eventually.of_forall fun u => ?_)
    change _ = heatKernel b u * ‖u‖ ^ s
    rw [hprofile hb u, mul_assoc]
  have hk {b : ℝ} (hb : 0 < b) : Integrable (heatKernel (N := N) b) := by
    simpa only [Real.rpow_zero, mul_one] using hmom hb (s := 0) le_rfl
  have hunit : (∫ u : Vec N, heatKernel 1 u) = 1 := by
    have heq : (fun u : Vec N => heatKernel 1 u) = fun u => I⁻¹ * heatGaussian u := by
      funext u
      simp only [heatKernel, Real.sqrt_one, one_pow, one_mul, inv_one, one_smul, I]
    rw [heq, integral_const_mul]
    change I⁻¹ * I = 1
    exact inv_mul_cancel₀ hI.ne'
  let A (r : ℝ) : ℝ := (K : ℝ) * r ^ (α : ℝ)
  have hshift (r : ℝ) : Continuous (fun u : Vec N => F (x - r • u)) :=
    (hF.continuous hα).comp (continuous_const.sub (continuous_id.const_smul r))
  have hbound {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (u : Vec N) :
      ‖heatKernel b u • (F (x - r • u) - F x)‖ ≤
        A r * (heatKernel b u * ‖u‖ ^ (α : ℝ)) := by
    have hdist : dist (x - r • u) x = r * ‖u‖ := by
      rw [dist_comm, dist_eq_norm, sub_sub_cancel, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hr]
    have hinc := hF.dist_le (x - r • u) x
    rw [dist_eq_norm, hdist, Real.mul_rpow hr (norm_nonneg u), ← mul_assoc] at hinc
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnonneg hb u), ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left hinc (hnonneg hb u)
  have hα₀ : 0 ≤ (α : ℝ) := NNReal.coe_nonneg α
  have hcenter {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
      Integrable (fun u : Vec N => heatKernel b u • (F (x - r • u) - F x)) :=
    ((hmom hb hα₀).const_mul (A r)).mono'
      ((hk hb).aestronglyMeasurable.smul
        ((hshift r).sub continuous_const).aestronglyMeasurable)
      (Eventually.of_forall (hbound hb hr))
  have havg {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
      Integrable (fun u : Vec N => heatKernel b u • F (x - r • u)) := by
    refine ((hcenter hb hr).add ((hk hb).smul_const (F x))).congr
      (Eventually.of_forall fun u => ?_)
    change heatKernel b u • (F (x - r • u) - F x) + heatKernel b u • F x = _
    rw [smul_sub, sub_add_cancel]
  have _htime : Integrable (fun u : Vec N => heatKernel t u • F (x - u)) := by
    simpa only [one_smul] using havg ht (r := 1) zero_le_one
  let a : ℝ := Real.sqrt t
  have ha : 0 < a := Real.sqrt_pos.2 ht
  let J : ℝ := a ^ Module.finrank ℝ (Vec N)
  have hJ : J ≠ 0 := pow_ne_zero _ ha.ne'
  let g (v : Vec N) : Vec M := heatKernel 1 v • F (x - a • v)
  have hpoint (u : Vec N) :
      heatKernel t u • F (x - u) = J⁻¹ • g (a⁻¹ • u) := by
    have hu : a • (a⁻¹ • u) = u := by
      rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    rw [heatKernel_eq_inv_sqrt_pow_mul_unit ht, mul_smul]
    change _ = J⁻¹ • (heatKernel 1 (a⁻¹ • u) • F (x - a • (a⁻¹ • u)))
    rw [hu]
  have hdil : (∫ u : Vec N, g (a⁻¹ • u)) = J • ∫ v : Vec N, g v :=
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Vec N)) g ha.le
  have hchange : (∫ u : Vec N, heatKernel t u • F (x - u)) = ∫ v : Vec N, g v := by
    simp_rw [hpoint]
    rw [integral_smul, hdil, smul_smul, inv_mul_cancel₀ hJ, one_smul]
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hconst : (∫ v : Vec N, heatKernel 1 v • F x) = F x := by
    rw [integral_smul_const, hunit, one_smul]
  have hsub : (∫ v : Vec N, g v) - F x =
      ∫ v : Vec N, heatKernel 1 v • (F (x - a • v) - F x) := by
    calc
      (∫ v : Vec N, g v) - F x =
          (∫ v : Vec N, g v) - (∫ v : Vec N, heatKernel 1 v • F x) := by
        rw [hconst]
      _ = ∫ v : Vec N, heatKernel 1 v • (F (x - a • v) - F x) := by
        simpa only [smul_sub] using
          (integral_sub (havg h1 ha.le) ((hk h1).smul_const (F x))).symm
  rw [hchange, hsub]
  calc
    ‖∫ v : Vec N, heatKernel 1 v • (F (x - a • v) - F x)‖ ≤
        ∫ v : Vec N, ‖heatKernel 1 v • (F (x - a • v) - F x)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ v : Vec N, A a * (heatKernel 1 v * ‖v‖ ^ (α : ℝ)) :=
      integral_mono_ae (hcenter h1 ha.le).norm ((hmom h1 hα₀).const_mul (A a))
        (Eventually.of_forall (hbound h1 ha.le))
    _ = _ := integral_const_mul _ _

end Schauder
