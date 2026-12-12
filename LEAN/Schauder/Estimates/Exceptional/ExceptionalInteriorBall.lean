import Schauder.Estimates.Superlinear.Interior.SuperlinearInteriorBallEstimate

/-! Local resolvent estimates with a scalar zeroth-order coefficient of either sign. -/

namespace Schauder

open Metric Set
open scoped ContDiff Laplacian NNReal

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The local Schauder estimate for the Laplacian with radial drift and a
scalar zeroth-order term. The zeroth-order term is part of the forcing
of the zero-eigenvalue resolvent. -/
theorem exists_exceptional_interior_ball_estimate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : ContDiffBump (0 : V)) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (terms : κ → SuperlinearResolventTerm V)
    (B E : ℝ≥0) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ 2 * ρ ≤ 1 ∧ ∃ C : ℝ≥0, 0 < C ∧
      ∀ {m : ℕ} (x : V) {r : ℝ≥0}, 0 < r → r ≤ ρ →
        ∀ {u g : V → AngularModes m} {b v : V → ℝ} {U G : ℝ≥0},
          HolderBoundOn α (ball x r) b B → HolderBoundOn α (ball x r) v E →
          ContDiffOn ℝ 2 u (ball x r) →
          HolderBoundOn α (ball x r) u U → HolderBoundOn α (ball x r) (fderiv ℝ u) U →
          HolderBoundOn α (ball x r) g G →
          (∀ y ∈ ball x r, Δ u y + b y • fderiv ℝ u y (e i₀) + v y • u y = g y) →
          ∀ j, HolderBoundOn α (ball x ((r : ℝ) / 2))
            (superlinearFrozenTerm (terms j) (fun _ => 0) u) ((C / r ^ 3) * (U + G)) := by
  obtain ⟨ρ, hρ, hρ₁, C, hC, hlocal⟩ :=
    exists_superlinear_interior_ball_estimate φ hα₀ hα₁ e i₀ terms
      (aMin := 1) (by norm_num) 0 B
  refine ⟨ρ, hρ, hρ₁, C * (1 + 2 * E), by positivity, ?_⟩
  intro m x r hr hrρ u g b v U G hb hv hu hU hD hg heq j
  have hforce := hg.sub (hv.smul hU)
  have hz (w : AngularModes m) : angularScale (fun _ => 0) w = 0 := by
    ext i
    simp only [angularScale_apply, Complex.ofReal_zero, zero_mul, PiLp.zero_apply]
  have hEq (y : V) (hy : y ∈ ball x r) :
      Δ u y + b y • fderiv ℝ u y (e i₀) -
        (1 : ℝ) • angularScale (fun _ => 0) (u y) = g y - v y • u y := by
    rw [hz, smul_zero, sub_zero, ← heq y hy, add_sub_cancel_right]
  have hbound :=
    hlocal (fun _ : Fin m => 0) (fun _ => le_rfl) x hr hrρ
      (a := fun _ => 1) (le_refl _) (LipschitzOnWith.of_dist_le_mul (by simp))
      hb hu hU hD hforce hEq j
  refine hbound.mono ?_
  calc
    _ = (C / r ^ 3) * ((1 + 2 * E) * U + G) := by ring
    _ ≤ (C / r ^ 3) * ((1 + 2 * E) * U + (1 + 2 * E) * G) := by
      gcongr
      exact le_mul_of_one_le_left' (le_add_right le_rfl)
    _ = _ := by rw [← mul_add, ← mul_assoc, div_mul_eq_mul_div]

end

end Schauder
