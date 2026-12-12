module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Tactic

public section

namespace Schauder

open MeasureTheory

theorem integrable_gaussian_radial_moment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    Integrable (fun x : E => ‖x‖ ^ s * Real.exp (-a * ‖x‖ ^ (2 : ℕ))) μ := by
  apply (integrable_fun_norm_addHaar
    (f := fun y : ℝ => y ^ s * Real.exp (-a * y ^ (2 : ℕ))) μ).2
  have hd : 0 ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h := integrableOn_rpow_mul_exp_neg_mul_sq ha
    (s := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + s)
    (by linarith : -1 < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + s)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro y hy
  have hy' : 0 < y := hy
  change
    y ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) + s) * Real.exp (-a * y ^ (2 : ℕ)) =
      y ^ (Module.finrank ℝ E - 1) * (y ^ s * Real.exp (-a * y ^ (2 : ℕ)))
  rw [Real.rpow_add hy', Real.rpow_natCast, mul_assoc]

theorem integrable_gaussian_profile_moment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (p : E → ℝ) (hp : AEStronglyMeasurable p μ) (m : ℕ) {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ x, |p x| ≤ C * (1 + ‖x‖ ^ m)) :
    Integrable (fun x : E => p x * Real.exp (-a * ‖x‖ ^ (2 : ℕ)) * ‖x‖ ^ s) μ := by
  have hms : 0 ≤ (m : ℝ) + s := add_nonneg (Nat.cast_nonneg m) hs
  have hmajor :
      Integrable (fun x : E =>
        C * (‖x‖ ^ s * Real.exp (-a * ‖x‖ ^ (2 : ℕ)) +
          ‖x‖ ^ ((m : ℝ) + s) * Real.exp (-a * ‖x‖ ^ (2 : ℕ)))) μ :=
    ((integrable_gaussian_radial_moment μ ha hs).add
      (integrable_gaussian_radial_moment μ ha hms)).const_mul C
  have hgauss : Continuous (fun x : E => Real.exp (-a * ‖x‖ ^ (2 : ℕ))) := by
    fun_prop
  have hpow : Continuous (fun x : E => ‖x‖ ^ s) :=
    (Real.continuous_rpow_const hs).comp continuous_norm
  refine hmajor.mono' ((hp.mul hgauss.aestronglyMeasurable).mul
    hpow.aestronglyMeasurable) ?_
  filter_upwards [] with x
  have hexp := (Real.exp_pos (-a * ‖x‖ ^ (2 : ℕ))).le
  have hpow_nonneg : 0 ≤ ‖x‖ ^ s := Real.rpow_nonneg (norm_nonneg x) _
  have hcombine : ‖x‖ ^ ((m : ℝ) + s) = ‖x‖ ^ m * ‖x‖ ^ s := by
    rw [Real.rpow_add_of_nonneg (norm_nonneg x) (Nat.cast_nonneg m) hs,
      Real.rpow_natCast]
  calc
    ‖p x * Real.exp (-a * ‖x‖ ^ (2 : ℕ)) * ‖x‖ ^ s‖ =
        |p x| * Real.exp (-a * ‖x‖ ^ (2 : ℕ)) * ‖x‖ ^ s := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hexp,
        abs_of_nonneg hpow_nonneg]
    _ ≤ C * (1 + ‖x‖ ^ m) * Real.exp (-a * ‖x‖ ^ (2 : ℕ)) * ‖x‖ ^ s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbound x) hexp) hpow_nonneg
    _ = C * (‖x‖ ^ s * Real.exp (-a * ‖x‖ ^ (2 : ℕ)) +
          ‖x‖ ^ ((m : ℝ) + s) * Real.exp (-a * ‖x‖ ^ (2 : ℕ))) := by
      rw [hcombine]
      ring

theorem integrable_gaussian_temperate_moment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (p : E → ℝ) (hp : Function.HasTemperateGrowth p) :
    Integrable (fun x : E => p x * Real.exp (-a * ‖x‖ ^ (2 : ℕ)) * ‖x‖ ^ s) μ := by
  obtain ⟨k, K, hK⟩ := hp.2 0
  refine integrable_gaussian_profile_moment μ ha hs p
    hp.1.continuous.aestronglyMeasurable k (C := |K| * (2 : ℝ) ^ k) (by positivity) ?_
  intro x
  have hx := hK x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hx
  have hpow (u : ℝ) (hu : 0 ≤ u) : (1 + u) ^ k ≤ (2 : ℝ) ^ k * (1 + u ^ k) := by
    have hbase : 0 ≤ 1 + u := by positivity
    by_cases h : u ≤ 1
    · calc
        (1 + u) ^ k ≤ (2 : ℝ) ^ k :=
          pow_le_pow_left₀ hbase (by linarith) k
        _ ≤ (2 : ℝ) ^ k * (1 + u ^ k) := by
          have hterm : (1 : ℝ) ≤ 1 + u ^ k := by linarith [pow_nonneg hu k]
          simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left hterm (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k))
    · calc
        (1 + u) ^ k ≤ (2 * u) ^ k :=
          pow_le_pow_left₀ hbase (by linarith [lt_of_not_ge h]) k
        _ = (2 : ℝ) ^ k * u ^ k := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ k * (1 + u ^ k) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    |p x| ≤ K * (1 + ‖x‖) ^ k := hx
    _ ≤ |K| * (1 + ‖x‖) ^ k :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ |K| * ((2 : ℝ) ^ k * (1 + ‖x‖ ^ k)) :=
      mul_le_mul_of_nonneg_left (hpow ‖x‖ (norm_nonneg x)) (abs_nonneg K)
    _ = (|K| * (2 : ℝ) ^ k) * (1 + ‖x‖ ^ k) := (mul_assoc _ _ _).symm

theorem integral_directional_derivative_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → ℝ} (v : E) (hg : Differentiable ℝ g) (h0 : Integrable g μ)
    (h1 : Integrable (fun x ↦ fderiv ℝ g x v) μ) :
    (∫ x, fderiv ℝ g x v ∂μ) = 0 := by
  have hconst : Differentiable ℝ (fun _ : E => (1 : ℝ)) := by fun_prop
  have h1' : Integrable (fun x => (1 : ℝ) * fderiv ℝ g x v) μ := by
    simpa only [one_mul] using h1
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := fun _ : E => (1 : ℝ)) (g := g)
    (by simp)
    h1'
    (by simpa only [one_mul] using h0)
    (fun x _ => hconst x)
    (fun x _ => hg x)
  simpa [fderiv_const] using hparts

section GaussianDerivativeCoefficients

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[local fun_prop]
theorem hasTemperateGrowth_real_inner_right (v : E) :
    Function.HasTemperateGrowth (fun x : E => ⟪x, v⟫) := by
  have h : (fun x : E => ⟪x, v⟫) = (innerSL ℝ v : E → ℝ) := by
    funext x
    change ⟪x, v⟫ = ⟪v, x⟫
    exact real_inner_comm _ _
  rw [h]
  exact (innerSL ℝ v).hasTemperateGrowth

theorem gaussian_first_polynomial_temperate (a : E) :
    Function.HasTemperateGrowth (fun x : E => -⟪x, a⟫ / 2) := by
  simp only [div_eq_mul_inv]
  fun_prop

theorem gaussian_second_polynomial_temperate (a b : E) :
    Function.HasTemperateGrowth (fun x : E =>
      ⟪x, a⟫ * ⟪x, b⟫ / 4 - ⟪a, b⟫ / 2) := by
  simp only [div_eq_mul_inv]
  fun_prop

theorem gaussian_third_polynomial_temperate (a b c : E) :
    Function.HasTemperateGrowth (fun x : E =>
      -(⟪x, a⟫ * ⟪x, b⟫ * ⟪x, c⟫) / 8 +
        (⟪a, b⟫ * ⟪x, c⟫ + ⟪a, c⟫ * ⟪x, b⟫ + ⟪b, c⟫ * ⟪x, a⟫) / 4) := by
  simp only [div_eq_mul_inv]
  fun_prop

end GaussianDerivativeCoefficients

end Schauder
