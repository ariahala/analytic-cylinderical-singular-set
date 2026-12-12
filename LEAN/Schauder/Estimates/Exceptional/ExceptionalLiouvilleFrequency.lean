module

public import Schauder.Estimates.Exceptional.ExceptionalEulerComplex
public import Schauder.Estimates.Exceptional.ExceptionalFrequencyPointwise
public import Schauder.Estimates.Exceptional.ExceptionalFrequencyTime
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Liouville uniqueness in logarithmic time with strip jet bounds

A Schwartz low-pass filter commutes with the equation. The fixed-band
Laplacian bound then yields the Volterra contraction on every filter scale.
-/

public section

namespace Schauder

open MeasureTheory ContinuousLinearMap
open scoped Convolution FourierTransform Laplacian SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]

/-- Uniqueness of the classical logarithmic equation once the uniform
interior bounds on strips have been obtained. -/
theorem exceptional_log_equation_eq_zero (b : OrthonormalBasis ι ℝ V)
    {k c : ℝ} (hk : 0 < k) (hc : 0 < c) {w w₁ w₂ : ℝ × V → ℂ}
    (hwc : Continuous w) (h₁c : Continuous w₁) (h₂c : Continuous w₂)
    (hstrip : ∀ T, ∃ B : ℝ, ∀ t ≤ T, ∀ y,
      ‖w (t, y)‖ ≤ B ∧ ‖w₁ (t, y)‖ ≤ B ∧ ‖w₂ (t, y)‖ ≤ B)
    (hd₁ : ∀ t y, HasDerivAt (fun s ↦ w (s, y)) (w₁ (t, y)) t)
    (hd₂ : ∀ t y, HasDerivAt (fun s ↦ w₁ (s, y)) (w₂ (t, y)) t)
    (hspace : ∀ t, ContDiff ℝ 2 (fun y ↦ w (t, y)))
    (hspaceb : ∀ t, ∃ B₁ B₂ : ℝ,
      let g := fun y ↦ w (t, y)
      (∀ i y, ‖fderiv ℝ g y (b i)‖ ≤ B₁) ∧
      (∀ i y, ‖fderiv ℝ (fun z ↦ fderiv ℝ g z (b i)) y (b i)‖ ≤ B₂))
    (heq : ∀ t y, w₂ (t, y) = (-c) • w (t, y) - k • w₁ (t, y) -
      Real.exp (2 * t) • (Δ (fun z ↦ w (t, z))) y) :
    ∀ t y, w (t, y) = 0 := by
  let χ : ContDiffBump (0 : V) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨C, hC, hBern⟩ := exists_exceptionalFrequency_convolution_pointwise_bound χ
  have hlow (j : ℕ) :
      let K : 𝓢(V, ℂ) := 𝓕⁻ (exceptionalFrequencyCutoff χ j)
      ∀ t, (K : V → ℂ) ⋆[lsmul ℂ ℂ] (fun y ↦ w (t, y)) = 0 := by
    intro K t₀
    let U (t : ℝ) : V → ℂ := (K : V → ℂ) ⋆[lsmul ℂ ℂ] (fun y ↦ w (t, y))
    let W (t : ℝ) : V → ℂ := (K : V → ℂ) ⋆[lsmul ℂ ℂ] (fun y ↦ w₁ (t, y))
    let G (t : ℝ) : V → ℂ := (Δ K : 𝓢(V, ℂ)) ⋆[lsmul ℂ ℂ] (fun y ↦ w (t, y))
    let F (t : ℝ) (y : V) : ℂ := (-Real.exp (2 * t)) • G t y
    have hU (t : ℝ) (y : V) : HasDerivAt (fun s ↦ U s y) (W t y) t :=
      exceptional_convolution_hasDerivAt K hwc h₁c (fun T ↦ by
        obtain ⟨B, hB⟩ := hstrip T
        exact ⟨B, fun t ht y ↦ ⟨(hB t ht y).1, (hB t ht y).2.1⟩⟩) hd₁ t y
    have hW (t : ℝ) (y : V) :
        HasDerivAt (fun s ↦ W s y) ((-c) • U t y - k • W t y + F t y) t := by
      have hD := exceptional_convolution_hasDerivAt K h₁c h₂c (fun T ↦ by
        obtain ⟨B, hB⟩ := hstrip T
        exact ⟨B, fun t ht y ↦ (hB t ht y).2⟩) hd₂ t y
      refine hD.congr_deriv ?_
      obtain ⟨B, hB⟩ := hstrip t
      obtain ⟨B₁, B₂, hB₁, hB₂⟩ := hspaceb t
      have hLap : ((K : V → ℂ) ⋆[lsmul ℂ ℂ] (Δ (fun z ↦ w (t, z)))) y = G t y :=
        exceptional_convolution_laplacian_eq b K (hspace t)
          (fun z ↦ (hB t le_rfl z).1) hB₁ hB₂ y
      have hLapCont : Continuous (Δ (fun z ↦ w (t, z))) :=
        (hspace t).continuous_laplacian
      have hLapB (z : V) : ‖Δ (fun x ↦ w (t, x)) z‖ ≤ (Fintype.card ι : ℝ) * B₂ := by
        rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
          (((hspace t).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)]
        exact (norm_sum_le _ _).trans (by
          simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
            Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hB₂ i z))
      have hI₀ : Integrable (fun z : V ↦ K z * w (t, y - z)) volume :=
        integrable_schwartz_mul_of_bound K (hwc.comp ((continuous_const (y := t)).prodMk ((continuous_const (y := y)).sub continuous_id)))
        (fun z ↦ (hB t le_rfl (y - z)).1)
      have hI₁ : Integrable (fun z : V ↦ K z * w₁ (t, y - z)) volume :=
        integrable_schwartz_mul_of_bound K (h₁c.comp ((continuous_const (y := t)).prodMk ((continuous_const (y := y)).sub continuous_id)))
        (fun z ↦ (hB t le_rfl (y - z)).2.1)
      have hIΔ : Integrable (fun z : V ↦ K z * Δ (fun x ↦ w (t, x)) (y - z)) volume :=
        integrable_schwartz_mul_of_bound K (hLapCont.comp ((continuous_const (y := y)).sub continuous_id)) (fun z ↦ hLapB (y - z))
      simp only [convolution_def, lsmul_apply, smul_eq_mul] at hLap
      simp only [U, W, F, convolution_def, lsmul_apply, smul_eq_mul, heq,
        mul_sub, mul_smul_comm]
      have hI₀' : Integrable (fun z : V ↦ (-c) • (K z * w (t, y - z))) volume :=
        hI₀.smul (-c)
      have hI₁' : Integrable (fun z : V ↦ k • (K z * w₁ (t, y - z))) volume :=
        hI₁.smul k
      have hIΔ' : Integrable (fun z : V ↦
          Real.exp (2 * t) • (K z * Δ (fun x ↦ w (t, x)) (y - z))) volume :=
        hIΔ.smul (Real.exp (2 * t))
      have hI₀₁ : Integrable (fun z : V ↦
          (-c) • (K z * w (t, y - z)) - k • (K z * w₁ (t, y - z))) volume :=
        hI₀'.sub hI₁'
      rw [integral_sub hI₀₁ hIΔ', integral_sub hI₀' hI₁',
        integral_smul, integral_smul, integral_smul, hLap]
      simp only [neg_smul, sub_eq_add_neg]
    have hFc (y : V) : Continuous (fun t ↦ F t y) := by
      have hG := continuous_exceptionalFrequency_convolution (Δ K) hwc (fun T ↦ by
        obtain ⟨B, hB⟩ := hstrip T
        exact ⟨B, fun t ht x ↦ (hB t ht x).1⟩)
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg).smul
        (hG.comp (continuous_id.prodMk (continuous_const (y := y))))
    have hPhase (T : ℝ) : ∃ B ≥ 0, ∀ t ≤ T, ∀ y, ‖(U t y, W t y)‖ ≤ B := by
      obtain ⟨B, hB⟩ := hstrip T
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB T le_rfl 0).1
      refine ⟨(∫ z, ‖K z‖) * B, mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hB0,
        fun t ht y ↦ ?_⟩
      rw [Prod.norm_def, max_le_iff]
      exact ⟨exceptional_norm_convolution_le K (fun x ↦ (hB t ht x).1) y,
        exceptional_norm_convolution_le K (fun x ↦ (hB t ht x).2.1) y⟩
    let L := C * ((2 : ℝ) ^ j * χ.rOut) ^ 2
    have hL : 0 ≤ L := mul_nonneg hC (sq_nonneg _)
    have hF (t M : ℝ) (hM : 0 ≤ M) (hUb : ∀ y, ‖U t y‖ ≤ M) (y : V) :
        ‖F t y‖ ≤ L * Real.exp (2 * t) * M := by
      obtain ⟨B, hB⟩ := hstrip t
      have hg : ‖G t y‖ ≤ L * M :=
        hBern j (f := fun x ↦ w (t, x))
          (hwc.comp ((continuous_const (y := t)).prodMk continuous_id))
          ⟨B, fun x ↦ (hB t le_rfl x).1⟩ M hM hUb y
      rw [show F t y = (-Real.exp (2 * t)) • G t y from rfl, norm_smul, norm_neg,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hg (Real.exp_nonneg _)).trans_eq (by ring)
    funext y
    exact exceptionalEuler_complex_eq_zero_of_slice_bound hk hc hL hU hW hFc hPhase hF t₀ y
  intro t y
  obtain ⟨B, hB⟩ := hstrip t
  have hzero := eq_zero_of_exceptionalFrequency_convolution_eq_zero χ
    (f := fun x ↦ w (t, x)) (hwc.comp ((continuous_const (y := t)).prodMk continuous_id)) (fun x ↦ (hB t le_rfl x).1)
    (fun j ↦ hlow j t)
  exact congrFun hzero y

end Schauder
