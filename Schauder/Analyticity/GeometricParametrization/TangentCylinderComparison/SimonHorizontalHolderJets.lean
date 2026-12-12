import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessChartCores

/-! # Quantitative Hölder bounds on the common horizontal charts -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff Topology

variable {X Y Z T : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Bounds for every derivative through order `N` and for the two-point
Hölder seminorm of the top derivative on the same horizontal domain. -/
def HorizontalHolderBound (S : Set X) (f : X → Y) (N : ℕ) (γ B : ℝ) : Prop :=
  (∀ j ≤ N, ∀ p ∈ S, ‖iteratedFDeriv ℝ j f p‖ ≤ B) ∧
    ∀ p ∈ S, ∀ q ∈ S,
      ‖iteratedFDeriv ℝ N f p - iteratedFDeriv ℝ N f q‖ ≤ B * dist p q ^ γ

/-- One extra bounded derivative gives every Hölder exponent on the fixed convex chart.
Using the value estimate for pairs at distance at least one keeps the constant independent
of the chart diameter. -/
theorem horizontalHolderBound_of_succ {S : Set X} {f : X → Y} {N : ℕ} {γ B : ℝ}
    (hS : Convex ℝ S) (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hjet : ∀ j ≤ N+1, ∀ x ∈ S, ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    HorizontalHolderBound S f N γ (2*B) := by
  refine ⟨fun j hj x hx => (hjet j (by omega) x hx).trans (by linarith), ?_⟩
  intro p hp q hq
  by_cases hd : dist p q ≤ 1
  · have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x hx => ((hf x hx).of_le (show ((N+1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv
        (m := N) (Nat.cast_lt.mpr (Nat.lt_succ_self N)))
      (fun x hx => by rw [norm_fderiv_iteratedFDeriv]; exact hjet (N+1) le_rfl x hx)
      hS hq hp
    rw [← dist_eq_norm p q] at h
    have hdγ : dist p q ≤ dist p q ^ γ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (dist_nonneg (x := p) (y := q)) hd hγ hγ₁
    exact h.trans (mul_le_mul (show B ≤ 2*B by linarith) hdγ dist_nonneg (by positivity))
  · have hone := Real.one_le_rpow (le_of_not_ge hd) hγ
    exact (norm_sub_le ..).trans ((add_le_add (hjet N (by omega) p hp)
      (hjet N (by omega) q hq)).trans (by nlinarith only [mul_le_mul_of_nonneg_left hone (show 0 ≤ 2*B by positivity)]))

/-- The change of variables and a fixed linear map multiply the aligned error bound by
a constant determined by the order, inverse derivatives and operator norm. -/
theorem norm_iteratedFDeriv_linear_comp_on {S : Set X} {U : Set Y} {v : X → Y} {u : Y → Z}
    (L : Z →L[ℝ] T) (hS : IsOpen S) (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v S)
    (hu : ContDiffOn ℝ ∞ u U) (hmaps : MapsTo v S U) {p : X} (hp : p ∈ S)
    {m j : ℕ} (hj : j ≤ m) {B D : ℝ} (hB : 0 ≤ B) (hD : 1 ≤ D)
    (houter : ∀ i ≤ m, ‖iteratedFDeriv ℝ i u (v p)‖ ≤ B)
    (hinner : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i v p‖ ≤ D) :
    ‖iteratedFDeriv ℝ j (L ∘ (u ∘ v)) p‖ ≤ (‖L‖ * m.factorial * D ^ m) * B := by
  have hc := norm_iteratedFDerivWithin_comp_le (n := j) hu hv (by simp)
    hU.uniqueDiffOn hS.uniqueDiffOn hmaps hp
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen _ hU (hmaps hp)]; exact houter i (hi.trans hj))
    (D := D) (fun i hi hi' => by
      rw [iteratedFDerivWithin_of_isOpen _ hS hp]
      exact (hinner i hi (hi'.trans hj)).trans (le_self_pow₀ hD (by omega)))
  rw [iteratedFDerivWithin_of_isOpen _ hS hp] at hc
  have hs := (hu.comp hv hmaps).contDiffAt (hS.mem_nhds hp)
  have hj' : (j.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hj
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (u ∘ v) p‖ := L.norm_iteratedFDeriv_comp_left hs (by simp)
    _ ≤ ‖L‖ * (m.factorial * B * D ^ m) := mul_le_mul_of_nonneg_left
      (hc.trans (mul_le_mul (mul_le_mul_of_nonneg_right hj' hB) (pow_le_pow_right₀ hD hj)
        (pow_nonneg (zero_le_one.trans hD) _) (by positivity))) (norm_nonneg _)
    _ = _ := by ring

end Schauder.Analyticity
