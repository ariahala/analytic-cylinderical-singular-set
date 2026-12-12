import Schauder.Estimates.Exceptional.ExceptionalAnnularEstimate

/-! The local weighted jets on an annular ball. -/

namespace Schauder

open Metric Set
open scoped ContDiff NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem holderBoundOn_annular_radial_factor {e : V} (he : ‖e‖ = 1)
    {α : ℝ≥0} (hα : α ≤ 1) :
    HolderBoundOn α (ball (0 : V) (1 / 16)) (fun x => 1 + superlinearRadius e x) 2 := by
  have habs (x : V) : |superlinearRadius e x| ≤ ‖x‖ := by
    simpa only [superlinearRadius, he, one_mul] using abs_real_inner_le_norm e x
  refine ⟨fun x hx => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  · change ‖1 + superlinearRadius e x‖ ≤ (2 : ℝ)
    have hn : ‖x‖ < (1 / 16 : ℝ) := mem_ball_zero_iff.mp hx
    calc
      _ ≤ ‖(1 : ℝ)‖ + ‖superlinearRadius e x‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one, Real.norm_eq_abs]; linarith only [habs x, hn]
  · have hxy : dist x y ≤ 1 := by
      have hd := dist_triangle_right x y (0 : V)
      linarith only [hd, mem_ball.mp hx, mem_ball.mp hy]
    have hp : dist x y ≤ dist x y ^ (α : ℝ) := by
      calc
        dist x y = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hxy α.coe_nonneg
          (by exact_mod_cast hα)
    have hd : dist (1 + superlinearRadius e x) (1 + superlinearRadius e y) ≤ dist x y := by
      rw [Real.dist_eq, add_sub_add_left_eq_sub, dist_eq_norm]
      change |⟪e, x⟫_ℝ - ⟪e, y⟫_ℝ| ≤ ‖x - y‖
      rw [← inner_sub_right]
      exact habs (x - y)
    exact hd.trans (hp.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The rescaled value and both weighted derivatives have the same
local size estimate and Hölder estimate in the fixed annular chart. -/
theorem exists_exceptional_annular_weighted_jets {ι : Type*} [Fintype ι]
    (φ : ContDiffBump (0 : V)) (k : ℕ) (c : ℝ) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) :
    ∃ C : ℝ≥0, ∀ (p : V) {q f : V → ℝ} {M G : ℝ≥0},
      let r := superlinearRadius (e i₀)
      let ρ := r p
      let T := fun x : V => p + ρ • x
      0 < ρ →
      ContDiffOn ℝ 2 q (ball p (ρ / 8)) →
      (∀ x ∈ ball p (ρ / 8), ‖q x‖ ≤ M) →
      HolderBoundOn α (ball (0 : V) (1 / 8)) (f ∘ T) G →
      (∀ x ∈ ball p (ρ / 8), superlinearRadialOperator (k : ℝ) (e i₀) q x + c * q x = f x) →
      let S := ball (0 : V) (1 / 16)
      HolderBoundOn α S (q ∘ T) (C * (M + G)) ∧
        (∀ i, HolderBoundOn α S (fun x => r (T x) * fderiv ℝ q (T x) (e i)) (C * (M + G))) ∧
        (∀ i j, HolderBoundOn α S
          (fun x => r (T x) ^ 2 * fderiv ℝ (fun y => fderiv ℝ q y (e j)) (T x) (e i))
          (C * (M + G))) := by
  obtain ⟨C, hC⟩ := exists_exceptional_annular_estimate φ k c hα₀ hα₁ e i₀
  refine ⟨16 * C, ?_⟩
  intro p q f M G r ρ T hρ hq hM hG heq S
  let R := fun x => 1 + r x
  let K := C * (M + G)
  have hmap : MapsTo T S (ball p (ρ / 8)) := by
    refine (mapsTo_exceptional_rescale_ball p hρ (1 / 16)).mono_right ?_
    exact ball_subset_ball (by linarith only [hρ])
  have hu (x : V) (hx : x ∈ S) : ContDiffAt ℝ 2 q (T x) :=
    hq.contDiffAt (isOpen_ball.mem_nhds (hmap hx))
  have hR : HolderBoundOn α S R 2 :=
    holderBoundOn_annular_radial_factor (e.orthonormal.norm_eq_one i₀) hα₁.le
  have hR₂ : HolderBoundOn α S (fun x => R x ^ 2) 8 := by
    simpa only [smul_eq_mul, sq, show (2 : ℝ≥0) * 2 * 2 = 8 by norm_num] using hR.smul hR
  have hcoord (x : V) : r (T x) = R x * ρ := by
    dsimp only [R, T, r]
    rw [superlinearRadius_rescale, show superlinearRadius (e i₀) p = ρ from rfl]
    ring
  obtain ⟨h₀, h₁, h₂⟩ := hC p hρ hq hM hG heq
  have hk : 16 * C * (M + G) = 16 * K := by rw [mul_assoc]
  rw [hk]
  refine ⟨h₀.mono (le_mul_of_one_le_left' (by norm_num)), ?_, ?_⟩
  · intro i
    have h := hR.smul (h₁ i)
    refine (h.congr ?_).mono ?_
    · intro x hx
      change R x * fderiv ℝ (fun y => q (p + ρ • y)) x (e i) =
        r (T x) * fderiv ℝ q (T x) (e i)
      rw [fderiv_spine_rescale_apply ((hu x hx).differentiableAt (by norm_num)),
        smul_eq_mul, ← mul_assoc, ← hcoord]
    · change 2 * 2 * K ≤ 16 * K
      exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  · intro i j
    have h := hR₂.smul (h₂ i j)
    refine (h.congr ?_).mono ?_
    · intro x hx
      change R x ^ 2 * fderiv ℝ (fun y => fderiv ℝ (fun z => q (p + ρ • z)) y (e j)) x (e i) =
        r (T x) ^ 2 * fderiv ℝ (fun y => fderiv ℝ q y (e j)) (T x) (e i)
      rw [fderiv_fderiv_spine_rescale_apply (hu x hx), smul_eq_mul, ← mul_assoc, ← mul_pow, ← hcoord]
    · change 2 * 8 * K ≤ 16 * K
      norm_num

end

end Schauder
