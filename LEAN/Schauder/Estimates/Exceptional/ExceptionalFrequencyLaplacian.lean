module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! Moving the tangential Laplacian across a Schwartz convolution. -/

public section

namespace Schauder

open MeasureTheory
open scoped Convolution Laplacian LineDeriv SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]

/-- A Schwartz factor times a bounded continuous function is integrable. -/
theorem integrable_schwartz_mul_of_bound (K : 𝓢(V, ℂ)) {g : V → ℂ}
    (hg : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    Integrable (fun x : V ↦ K x * g x) (volume : Measure V) := by
  refine (K.integrable.norm.mul_const M).mono'
    (K.continuous.mul hg).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

/-- The Laplacian moves from a bounded `C²` function with bounded first and second
coordinate derivatives onto the Schwartz factor. -/
theorem exceptional_convolution_laplacian_eq (b : OrthonormalBasis ι ℝ V)
    (K : 𝓢(V, ℂ)) {g : V → ℂ} (hg : ContDiff ℝ 2 g)
    {M₀ M₁ M₂ : ℝ} (h₀ : ∀ x, ‖g x‖ ≤ M₀)
    (h₁ : ∀ i x, ‖fderiv ℝ g x (b i)‖ ≤ M₁)
    (h₂ : ∀ i x, ‖fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i)‖ ≤ M₂)
    (x : V) :
    ((K : V → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (Δ g)) x =
      ((Δ K : 𝓢(V, ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ] g) x := by
  let g₀ : V → ℂ := fun z ↦ g (x - z)
  let g₁ (i : ι) : V → ℂ := -(fun z ↦ fderiv ℝ g (x - z) (b i))
  let g₂ (i : ι) : V → ℂ := fun z ↦
    fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) (x - z) (b i)
  let K₁ (i : ι) : 𝓢(V, ℂ) := ∂_{b i} K
  let K₂ (i : ι) : 𝓢(V, ℂ) := ∂_{b i} (K₁ i)
  have hg₁ (i : ι) : ContDiff ℝ 1 (fun z ↦ fderiv ℝ g z (b i)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgc₀ : Continuous g₀ := hg.continuous.comp (continuous_const.sub continuous_id)
  have hgc₁ (i : ι) : Continuous (g₁ i) :=
    ((hg₁ i).continuous.comp (continuous_const.sub continuous_id)).neg
  have hgc₂ (i : ι) : Continuous (g₂ i) :=
    (((hg₁ i).continuous_fderiv one_ne_zero).clm_apply continuous_const).comp (continuous_const.sub continuous_id)
  have hA (z : V) : HasFDerivAt (fun y : V ↦ x - y) (-ContinuousLinearMap.id ℝ V) z := by
    simpa only [id_eq] using (hasFDerivAt_id z).const_sub x
  have hgd₀ (i : ι) (z : V) : HasLineDerivAt ℝ g₀ (g₁ i z) z (b i) := by
    have h := ((hg.differentiable (by norm_num) (x - z)).hasFDerivAt.comp z (hA z)).hasLineDerivAt (b i)
    simpa only [g₀, g₁, Function.comp_def, Pi.neg_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg] using h
  have hgd₁ (i : ι) (z : V) : HasLineDerivAt ℝ (g₁ i) (g₂ i z) z (b i) := by
    have h := ((hg₁ i).differentiable (by norm_num) (x - z)).hasFDerivAt.comp z (hA z)
    simpa only [g₁, g₂, Function.comp_def, Pi.neg_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, neg_neg] using (h.neg).hasLineDerivAt (b i)
  have hKd₀ (i : ι) (z : V) : HasLineDerivAt ℝ K (K₁ i z) z (b i) := by
    rw [show K₁ i z = fderiv ℝ (K : V → ℂ) z (b i) from
      SchwartzMap.lineDerivOp_apply_eq_fderiv (b i) K z]
    exact (K.differentiable z).hasFDerivAt.hasLineDerivAt _
  have hKd₁ (i : ι) (z : V) : HasLineDerivAt ℝ (K₁ i) (K₂ i z) z (b i) := by
    rw [show K₂ i z = fderiv ℝ (K₁ i : V → ℂ) z (b i) from
      SchwartzMap.lineDerivOp_apply_eq_fderiv (b i) (K₁ i) z]
    exact ((K₁ i).differentiable z).hasFDerivAt.hasLineDerivAt _
  have hgBd₁ (i : ι) (z : V) : ‖g₁ i z‖ ≤ M₁ := by
    simpa only [g₁, Pi.neg_apply, norm_neg] using h₁ i (x - z)
  have hI₁ (i : ι) : (∫ z, K z * g₂ i z) = - ∫ z, K₁ i z * g₁ i z :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
      (integrable_schwartz_mul_of_bound (K₁ i) (hgc₁ i) (hgBd₁ i))
      (integrable_schwartz_mul_of_bound K (hgc₂ i) (fun z ↦ h₂ i (x - z)))
      (integrable_schwartz_mul_of_bound K (hgc₁ i) (hgBd₁ i)) (fun z _ ↦ hKd₀ i z) (fun z _ ↦ hgd₁ i z)
  have hI₀ (i : ι) : (∫ z, K₁ i z * g₁ i z) = - ∫ z, K₂ i z * g₀ z :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
      (integrable_schwartz_mul_of_bound (K₂ i) hgc₀ (fun z ↦ h₀ (x - z)))
      (integrable_schwartz_mul_of_bound (K₁ i) (hgc₁ i) (hgBd₁ i))
      (integrable_schwartz_mul_of_bound (K₁ i) hgc₀ (fun z ↦ h₀ (x - z)))
      (fun z _ ↦ hKd₁ i z) (fun z _ ↦ hgd₀ i z)
  have hΔg (z : V) : Δ g (x - z) = ∑ i, g₂ i z := by
    exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (x - z))
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    SchwartzMap.laplacian_eq_sum b, hΔg, sum_apply, Finset.sum_mul, Finset.mul_sum]
  change (∫ z, ∑ i, K z * g₂ i z) = ∫ z, ∑ i, K₂ i z * g₀ z
  rw [integral_finsetSum _ (fun i _ ↦
      integrable_schwartz_mul_of_bound K (hgc₂ i) (fun z ↦ h₂ i (x - z))),
    integral_finsetSum _ (fun i _ ↦
      integrable_schwartz_mul_of_bound (K₂ i) hgc₀ (fun z ↦ h₀ (x - z)))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hI₁ i, hI₀ i, neg_neg]

end Schauder
