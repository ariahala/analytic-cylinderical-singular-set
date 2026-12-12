import Schauder.Estimates.Exceptional.ExceptionalInteriorScalar
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineCoefficients
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineRescale
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineRescaledData

/-! Scalar Schauder estimates at a fixed fraction of the distance to the spine. -/

namespace Schauder

open Metric Set
open scoped ContDiff Laplacian NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Rescaling by a positive center radius maps the fixed ball to its
corresponding annular ball. -/
theorem mapsTo_exceptional_rescale_ball (p : V) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    MapsTo (fun x : V => p + ρ • x) (ball (0 : V) t) (ball p (ρ * t)) := by
  intro x hx
  have h := mem_ball_zero_iff.mp hx
  apply mem_ball.mpr
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
  exact mul_lt_mul_of_pos_left h hρ

/-- Normalize an annular ball by its center radius. The local estimates for
the rescaled value and its first and second base derivatives depend only
on the given size of the solution and the Hölder bound of the rescaled source. -/
theorem exists_exceptional_annular_estimate {ι : Type*} [Fintype ι]
    (φ : ContDiffBump (0 : V)) (k : ℕ) (c : ℝ) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) :
    ∃ C : ℝ≥0, ∀ (p : V) {q f : V → ℝ} {M G : ℝ≥0},
      let ρ := superlinearRadius (e i₀) p
      let T := fun x : V => p + ρ • x
      0 < ρ →
      ContDiffOn ℝ 2 q (ball p (ρ / 8)) →
      (∀ x ∈ ball p (ρ / 8), ‖q x‖ ≤ M) →
      HolderBoundOn α (ball (0 : V) (1 / 8)) (f ∘ T) G →
      (∀ x ∈ ball p (ρ / 8), superlinearRadialOperator (k : ℝ) (e i₀) q x + c * q x = f x) →
      let u := q ∘ T
      let S := ball (0 : V) (1 / 16)
      HolderBoundOn α S u (C * (M + G)) ∧
        (∀ i, HolderBoundOn α S (fun x => fderiv ℝ u x (e i)) (C * (M + G))) ∧
        (∀ i j, HolderBoundOn α S
          (fun x => fderiv ℝ (fun y => fderiv ℝ u y (e j)) x (e i)) (C * (M + G))) := by
  let v := e i₀
  have hv : ‖v‖ = 1 := e.orthonormal.norm_eq_one i₀
  obtain ⟨C, hC⟩ := exists_exceptional_scalar_interior_estimate φ hα₀ hα₁ e i₀
    (2 * (k + 1)) (‖c‖₊ * 8) (r := 1 / 16) (R := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨16 * C, ?_⟩
  intro p q f M G ρ T hρ hq hM hG heq u S
  let S' := ball (0 : V) (1 / 8)
  let a (x : V) := ((1 + superlinearRadius v x) ^ 2)⁻¹
  let b (x : V) := ((k : ℝ) + 1) / (1 + superlinearRadius v x)
  have hT : MapsTo T S' (ball p (ρ / 8)) := by
    simpa only [T, S', div_eq_mul_inv, one_mul] using mapsTo_exceptional_rescale_ball p hρ (1 / 8)
  have hRad (x : V) (hx : x ∈ S') : 0 < superlinearRadius v (T x) := by
    have hx' : ‖x‖ < 1 / 8 := mem_ball_zero_iff.mp hx
    have habs : |superlinearRadius v x| ≤ ‖x‖ := by
      simpa only [superlinearRadius, hv, one_mul] using abs_real_inner_le_norm v x
    have ht : 0 < 1 + superlinearRadius v x := by
      linarith only [hx', (abs_le.mp habs).1]
    rw [show superlinearRadius v (T x) = ρ * (1 + superlinearRadius v x) by
      dsimp only [T]
      rw [superlinearRadius_rescale, show superlinearRadius v p = ρ from rfl]
      ring]
    exact mul_pos hρ ht
  have hu : ContDiffOn ℝ 2 u S' :=
    hq.comp (contDiff_const.add (contDiff_id.const_smul ρ)).contDiffOn hT
  obtain ⟨_, _, ha, hb⟩ := superlinear_spine_coefficient_bounds hv k hα₁.le
  have hsrc : HolderBoundOn α S' (fun x => a x • f (T x)) (16 * G) := by
    simpa only [Function.comp_apply, show (2 : ℝ≥0) * 8 = 16 by norm_num] using ha.smul hG
  have hV : HolderBoundOn α S' (fun x => c * a x) (‖c‖₊ * 8) :=
    ha.const_smul c
  have hEq (x : V) (hx : x ∈ S') :
      Δ u x + b x * fderiv ℝ u x v + (c * a x) * u x = a x • f (T x) := by
    have hqdiff := (hq.contDiffAt (isOpen_ball.mem_nhds (hT hx))).differentiableAt (by norm_num)
    have hNorm : superlinearRadius v (T x) ^ 2 • Δ q (T x) +
        fderiv ℝ q (T x) ((((k : ℝ) + 1) * superlinearRadius v (T x)) • v) =
          f (T x) + (-c * q (T x)) := by
      have h := heq _ (hT hx)
      rw [superlinearRadialOperator] at h
      simpa only [smul_eq_mul, neg_mul, ← sub_eq_add_neg] using eq_sub_of_add_eq h
    have h := superlinear_spine_rescaled_equation (p := p) (x := x) (e := v)
      (Aq := fun y => -c * q y) rfl (hRad x hx) hqdiff hNorm
    change Δ u x + b x • fderiv ℝ u x v - a x • (-c * q (T x)) = _ at h
    rw [smul_eq_mul, smul_eq_mul, neg_mul, mul_neg, sub_neg_eq_add,
      ← mul_assoc, mul_comm (a x) c] at h
    exact h
  obtain ⟨hU, hD, hDD⟩ := hC (0 : V) hb hV hu (fun x hx => hM _ (hT hx)) hsrc hEq
  have hbound : C * (M + 16 * G) ≤ 16 * C * (M + G) := by
    have hM' : M ≤ 16 * M := le_mul_of_one_le_left' (by norm_num)
    calc
      C * (M + 16 * G) ≤ C * (16 * M + 16 * G) :=
        mul_le_mul_of_nonneg_left (add_le_add hM' le_rfl) zero_le
      _ = 16 * C * (M + G) := by ring
  exact ⟨hU.mono hbound, fun i => (hD i).mono hbound, fun i j => (hDD i j).mono hbound⟩

end

end Schauder
