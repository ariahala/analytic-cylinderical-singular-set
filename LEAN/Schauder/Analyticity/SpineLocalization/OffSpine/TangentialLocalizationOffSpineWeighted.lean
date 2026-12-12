import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpine
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineJets

/-!
# Weighted off-spine estimates for the superlinear component
-/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff Laplacian NNReal RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem offSpine_relativeRadius_eq {v p x : V} {ρ : ℝ}
    (hr₀ : 0 < superlinearRadius v p) :
    superlinearRadius v (p + ρ • x) / superlinearRadius v p =
      1 + superlinearRadius v ((ρ / superlinearRadius v p) • x) := by
  let r₀ := superlinearRadius v p
  have hr : r₀ ≠ 0 := hr₀.ne'
  rw [superlinearRadius_rescale]
  change (r₀ + ρ * superlinearRadius v x) / r₀ =
    1 + superlinearRadius v ((ρ / r₀) • x)
  simp only [superlinearRadius, real_inner_smul_right]
  rw [add_div, div_self hr, mul_div_right_comm]

/-- The weighted superlinear spectral jets on an off-spine ball are
bounded by the rescaled forcing bound and the solution's supremum
multiplied by the inverse square of the scale ratio. -/
theorem exists_uniform_superlinear_offSpine_weighted_estimate
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : ContDiffBump (0 : V)) (k : ℕ)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (terms : κ → SuperlinearResolventTerm V) :
    let v := e i₀
    let S := ball (0 : V) (1 / 8)
    ∃ C : ℝ≥0, ∀ (eigen : ℕ → ℝ), (∀ i, 0 ≤ eigen i) →
      ∀ (p : V) {ρ : ℝ}, 0 < ρ → ρ ≤ superlinearRadius v p →
        ∀ {q Aq f : V → CountableAngularModes} {M G : ℝ≥0},
          let T := fun x : V => p + ρ • x
          let U := ball p (ρ * (1 / 8))
          let ratio : ℝ≥0 := (ρ / superlinearRadius v p).toNNReal
          ContDiffOn ℝ 2 q U →
          (∀ x ∈ U, ‖q x‖ ≤ M) →
          HolderBoundOn α S (fun x => f (T x)) G →
          (∀ x ∈ U, ∀ i, Aq x i = (eigen i : ℂ) * q x i) →
          (∀ x ∈ U, superlinearRadius v x ^ 2 • Δ q x +
            fderiv ℝ q x ((((k : ℝ) + 1) * superlinearRadius v x) • v) = f x + Aq x) →
          ∀ j, ∃ F : ball (0 : V) (1 / 16) → CountableAngularModes,
            (∀ x i, F x i = superlinearWeightedSpectralTerm (terms j) eigen v q (T x) i) ∧
            (∀ x, ‖F x‖ ≤ (C * (G + (ratio ^ 2)⁻¹ * M) : ℝ≥0)) ∧
            HolderWith (C * (G + (ratio ^ 2)⁻¹ * M)) α F := by
  intro v S
  obtain ⟨C, hC⟩ := exists_uniform_superlinear_offSpine_interior_estimate φ k hα₀ hα₁ e i₀ terms
  refine ⟨16 * C, ?_⟩
  intro eigen heigen p ρ hρ hρp q Aq f M G T U ratio hq hM hf hGraph hEq j
  obtain ⟨F, hF, hSize, hHolder⟩ :=
    hC eigen heigen p hρ hρp hq hM hf hGraph hEq j
  let r₀ := superlinearRadius v p
  have hr₀ : 0 < r₀ := hρ.trans_le hρp
  have hRatio : (ratio : ℝ) = ρ / r₀ := Real.coe_toNNReal _ (div_nonneg hρ.le hr₀.le)
  have hRatioPos : (0 : ℝ) < ratio := by
    rw [hRatio]
    exact div_pos hρ hr₀
  have hRatio₀ : ratio ≠ 0 := by exact_mod_cast hRatioPos.ne'
  have hRatio₁ : (ratio : ℝ) ≤ 1 := by
    rw [hRatio]
    exact (div_le_one₀ hr₀).mpr hρp
  let W := ball (0 : V) (1 / 16)
  have hWS : W ⊆ S := ball_subset_ball (by norm_num)
  have hWU : MapsTo T W U := fun _ hx =>
    mapsTo_exceptional_rescale_ball p hρ (1 / 8) (hWS hx)
  let a (x : V) := superlinearOffSpineJetFactor (terms j) (ratio : ℝ)
    (1 + superlinearRadius v ((ratio : ℝ) • x))
  have ha : HolderBoundOn α W a 8 :=
    (superlinearOffSpineJetFactor_holderBoundOn (terms j)
      (e.orthonormal.norm_eq_one i₀) hα₁.le ratio.coe_nonneg hRatio₁).mono_set hWS
  have haSub : HolderBoundOn α (univ : Set W) (fun x => a x) 8 :=
    ⟨fun x _ => ha.norm_le x x.property, ha.holder.holderWith.holderOnWith univ⟩
  have hFSub : HolderBoundOn α (univ : Set W) F (C * (M + ratio ^ 2 * G)) :=
    ⟨fun x _ => hSize x, HolderWith.holderOnWith hHolder univ⟩
  let Q : W → CountableAngularModes := fun x => ((↑((ratio ^ 2)⁻¹) : ℝ)) • (a x • F x)
  have hNorm : ‖(↑((ratio ^ 2)⁻¹) : ℝ)‖₊ = (ratio ^ 2)⁻¹ :=
    NNReal.eq (Real.norm_of_nonneg (NNReal.coe_nonneg _))
  have hBound : (ratio ^ 2)⁻¹ * (2 * 8 * (C * (M + ratio ^ 2 * G))) =
      (16 * C) * (G + (ratio ^ 2)⁻¹ * M) := by
    calc
      _ = (16 * C) * ((ratio ^ 2)⁻¹ * M + ((ratio ^ 2)⁻¹ * ratio ^ 2) * G) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hRatio₀), one_mul, add_comm]
  have hQ := (haSub.smul hFSub).const_smul (↑((ratio ^ 2)⁻¹) : ℝ)
  change HolderBoundOn α (univ : Set W) Q
    (‖(↑((ratio ^ 2)⁻¹) : ℝ)‖₊ * (2 * 8 * (C * (M + ratio ^ 2 * G)))) at hQ
  rw [hNorm, hBound] at hQ
  refine ⟨Q, ?_, fun x => hQ.norm_le x trivial, ?_⟩
  · intro x i
    have hqAt := hq.contDiffAt (isOpen_ball.mem_nhds (hWU x.property))
    have hRelative : superlinearRadius v (T x) / r₀ =
        1 + superlinearRadius v ((ratio : ℝ) • (x : V)) := by
      rw [hRatio]
      exact offSpine_relativeRadius_eq hr₀
    have hTransport := superlinearWeightedSpectralTerm_offSpine_rescale
      (terms j) eigen (e := v) (p := p) (x := (x : V)) hρ hr₀ hqAt i
    change (((ρ / r₀) ^ 2 : ℝ) : ℂ) *
        superlinearWeightedSpectralTerm (terms j) eigen v q (T x) i =
        (superlinearOffSpineJetFactor (terms j) (ρ / r₀)
          (superlinearRadius v (T x) / r₀) : ℂ) *
          superlinearSpectralTerm (terms j) (fun i => (ρ / r₀) ^ 2 * eigen i) (q ∘ T) x i
        at hTransport
    rw [← hRatio, hRelative] at hTransport
    change ((((ratio : ℝ) ^ 2) : ℝ) : ℂ) *
        superlinearWeightedSpectralTerm (terms j) eigen v q (T x) i =
        (a x : ℂ) * superlinearSpectralTerm (terms j)
          (fun i => (ratio : ℝ) ^ 2 * eigen i) (q ∘ T) x i at hTransport
    have hCancel : (↑((ratio ^ 2)⁻¹) : ℝ) * (ratio : ℝ) ^ 2 = 1 := by
      rw [NNReal.coe_inv, NNReal.coe_pow, inv_mul_cancel₀ (pow_ne_zero _ hRatioPos.ne')]
    simp only [Q, lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, hF]
    rw [← hTransport, ← mul_assoc, ← Complex.ofReal_mul, hCancel, Complex.ofReal_one, one_mul]
  · exact holderOnWith_univ.mp hQ.holder

end Schauder.Analyticity
