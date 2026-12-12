import Schauder.Geometry.Link.Spectral.LinkOrderOneSpectralComparison
import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiUpperBound

/-! Bessel estimates for spectral coefficients of smooth normal sections. -/

namespace Schauder

open MeasureTheory
open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The weighted finite coefficient sums are controlled by the smooth
geometric Sobolev norm, uniformly over link atlases. -/
theorem exists_uniform_sum_shifted_pow_value_coeff_sq_le
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {shift : ℝ} (hshift : 1 ≤ shift)
    (henergy : ∀ (A : LinkAtlas l Γ) (u v : SmoothNormalSection A),
      (∀ (j : Fin A.count) (p : (A.param j).source), (v.val ((A.param j) p.val)).val =
        shift • (u.val ((A.param j) p.val)).val - linkJacobiAt A u j p) →
      linkSobolevNormSq A 1 u ≤ (∫ θ, ⟪(u.val θ).val, (v.val θ).val⟫_ℝ ∂A.riemannianVolume) ∧
      (∫ θ, ⟪(u.val θ).val, (v.val θ).val⟫_ℝ ∂A.riemannianVolume) ≤
        shift * linkSobolevNormSq A 1 u)
    (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : LinkAtlas l Γ) (I : Type*) (μ : I → ℝ)
      (U : I → SmoothNormalSection A) (b : I → LinkJetL2 A 0),
      Orthonormal ℝ b → (∀ i, satisfies_link_eigen_equation A (μ i) (U i)) →
      (∀ i, (smoothLinkSobolev A hsphere 0 (U i)).val = b i) →
      ∀ (F : Finset I) (u : SmoothNormalSection A),
        (∑ i ∈ F, (shift + μ i) ^ s * ⟪b i, (smoothLinkSobolev A hsphere 0 u).val⟫_ℝ ^ 2) ≤
          (C * ‖smoothLinkSobolev A hsphere s u‖) ^ 2 := by
  induction s using Nat.twoStepInduction with
  | zero =>
    refine ⟨1, zero_le_one, fun A _ _ _ b hb _ _ F u => ?_⟩
    simp only [pow_zero, one_mul]
    change _ ≤ ‖(smoothLinkSobolev A hsphere 0 u).val‖ ^ 2
    simpa only [Real.norm_eq_abs, sq_abs] using
      hb.sum_inner_products_le (s := F) (smoothLinkSobolev A hsphere 0 u).val
  | one =>
    refine ⟨Real.sqrt shift, Real.sqrt_nonneg _, fun A _ μ U b hb hU hrep F u => ?_⟩
    obtain ⟨v, hv⟩ := A.exists_shiftedJacobi_smoothSection hsphere shift u
    have h := sum_shifted_value_coeff_sq_le_orderOne_normSq A hsphere shift (henergy A)
      F μ U hU hb hrep u v hv
    simpa only [pow_one, mul_pow, Real.sq_sqrt (zero_le_one.trans hshift),
      norm_sq_smoothLinkSobolev] using h
  | more m hm _ =>
    obtain ⟨C, hC, hCm⟩ := hm
    obtain ⟨D, hD, hDm⟩ := exists_uniform_global_shiftedJacobi_norm_le (l := l) hsphere shift m
    refine ⟨C * D, mul_nonneg hC hD, ?_⟩
    intro A I μ U b hb hU hrep F u
    obtain ⟨v, hv⟩ := A.exists_shiftedJacobi_smoothSection hsphere shift u
    have hweight :
        (∑ i ∈ F, (shift + μ i) ^ (m + 2) * ⟪b i, (smoothLinkSobolev A hsphere 0 u).val⟫_ℝ ^ 2) =
          ∑ i ∈ F, (shift + μ i) ^ m * ⟪b i, (smoothLinkSobolev A hsphere 0 v).val⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := inner_smoothLinkSobolev_zero_shiftedJacobi_eigenmode A hsphere shift (μ i)
        u v (U i) hv (hU i)
      rw [hrep i] at h
      rw [h, pow_add, mul_pow, mul_assoc]
    have hnorm := hDm A u v hv
    simp only [← norm_smoothLinkSobolev A hsphere] at hnorm
    rw [hweight]
    apply (hCm A I μ U b hb hU hrep F v).trans
    rw [mul_assoc]
    exact (sq_le_sq₀ (mul_nonneg hC (norm_nonneg _))
      (mul_nonneg hC (mul_nonneg hD (norm_nonneg _)))).2
        (mul_le_mul_of_nonneg_left hnorm hC)

end Schauder
