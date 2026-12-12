import Schauder.Analyticity.Deduction.CauchyMajorization.CauchyMajorant
import Schauder.Analyticity.Deduction.CauchyMajorization.CauchyRadius

/-!
# Tangential factorial estimate from a localized recurrence

This is the scalar part of the proof common to the minimal-submanifold and
harmonic-map cases. The application supplies the finite-order bounds, the
localization estimate, and the bound on the nonlinear composition remainder.
-/

open scoped BigOperators

namespace Schauder.Analyticity

/-- Convert the radius-loss and ordered-composition bounds to a single
factorial estimate. Constants are chosen before the small initial data and
are uniform in the derivative order. -/
theorem tangential_factorial_bound_of_recurrence
    (inner outer C₀ C C₁ Λ : ℝ) (hinner : inner < outer)
    (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hC₁ : 0 ≤ C₁) (hΛ : 1 ≤ Λ) :
    ∃ ε₀ L : ℝ, 0 < ε₀ ∧ 0 < L ∧
      ∀ (ε : ℝ) (N remainder : ℕ → ℝ → ℝ), 0 ≤ ε → ε ≤ ε₀ →
      (∀ p R, R ∈ Set.Ico inner outer → 0 ≤ N p R) →
      (∀ R ∈ Set.Ico inner outer, N 0 R ≤ N 0 outer) →
      N 0 outer ≤ C₀ * ε →
      (∀ p : ℕ, 0 < p → BddAbove
        ((fun R => cauchyRadiusWeight outer p R * N p R) '' Set.Ico inner outer)) →
      (∀ p : ℕ, 0 < p → ∀ T ∈ Set.Ico inner outer, 0 ≤ remainder p T ∧
        remainder p T / (p.factorial : ℝ) ≤
          C₁ * ∑ ν ∈ Finset.range (p - 1), Λ ^ (ν + 2) *
            orderedCompositionSum (fun j => N j T / (j.factorial : ℝ)) (ν + 2) p) →
      (∀ p : ℕ, 0 < p → ∀ R ∈ Set.Ico inner outer, ∀ T ∈ Set.Ico inner outer, R < T →
        N p R ≤ C * ε * N p T + C / (T - R) * N (p - 1) T + remainder p T) →
      ∀ p : ℕ, N p inner ≤ C₀ * ε * L ^ p * (p.factorial : ℝ) := by
  let E := Real.exp 1
  let D := 1 + 2 * E * (C + C₁)
  have hE : 0 < E := Real.exp_pos 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  obtain ⟨η, K, hη, hK, hmajorant⟩ := cauchy_majorant D Λ hD hΛ
  have ht : 0 < outer - inner := sub_pos.mpr hinner
  refine ⟨min (1 / (2 * (E * C))) (η / C₀), K / (outer - inner), by positivity,
    div_pos (lt_of_lt_of_le zero_lt_one hK) ht, ?_⟩
  intro ε N remainder hε hε₀ hN hzero hinitial hfinite hrem hrec
  let a := cauchyRadiusCoefficient N inner outer
  let S (p : ℕ) := ∑ ν ∈ Finset.range (p - 1), Λ ^ (ν + 2) *
    orderedCompositionSum a (ν + 2) p
  have hcoeff (p : ℕ) {R : ℝ} (hR : R ∈ Set.Ico inner outer) :
      cauchyRadiusWeight outer p R * N p R ≤ a p :=
    le_cauchyRadiusCoefficient hR hzero hfinite p
  have ha (p : ℕ) : 0 ≤ a p := by
    have hI : inner ∈ Set.Ico inner outer := ⟨le_rfl, hinner⟩
    have hN₀ := hN p inner hI
    refine le_trans ?_ (hcoeff p hI)
    unfold cauchyRadiusWeight
    positivity
  have hS (p : ℕ) : 0 ≤ S p :=
    Finset.sum_nonneg fun ν _ => mul_nonneg (pow_nonneg hΛ₀ _) (orderedCompositionSum_nonneg ha _ _)
  have hεη : a 0 ≤ η := by
    change cauchyRadiusCoefficient N inner outer 0 ≤ η
    simp only [cauchyRadiusCoefficient, ite_true]
    have h := (le_min_iff.mp hε₀).2
    exact hinitial.trans (by rw [mul_comm]; exact (le_div_iff₀ hC₀pos).mp h)
  have hsmall : E * (C * ε) ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * (E * C) by positivity)).mp (le_min_iff.mp hε₀).1
    linarith only [h]
  have hweighted (p : ℕ) (hp : 0 < p) (T : ℝ) (hT : T ∈ Set.Ico inner outer) :
      0 ≤ remainder p T ∧ cauchyRadiusWeight outer p T * remainder p T ≤ C₁ * S p := by
    obtain ⟨hrem₀, hr⟩ := hrem p hp T hT
    refine ⟨hrem₀, ?_⟩
    let d := outer - T
    let b (j : ℕ) := N j T / (j.factorial : ℝ)
    let bw (j : ℕ) := d ^ j * b j
    have hd : 0 ≤ d := sub_nonneg.mpr hT.2.le
    have hb (j : ℕ) : 0 ≤ b j := div_nonneg (hN j T hT) (by positivity)
    have hbw (j : ℕ) : 0 ≤ bw j := mul_nonneg (pow_nonneg hd _) (hb j)
    have hbw_le (j : ℕ) : bw j ≤ a j := by
      calc
        bw j = cauchyRadiusWeight outer j T * N j T := by
          dsimp [bw, b, d, cauchyRadiusWeight]
          ring
        _ ≤ a j := hcoeff j hT
    calc
      cauchyRadiusWeight outer p T * remainder p T =
          d ^ p * (remainder p T / (p.factorial : ℝ)) := by
        unfold cauchyRadiusWeight
        ring
      _ ≤ d ^ p * (C₁ * ∑ ν ∈ Finset.range (p - 1),
          Λ ^ (ν + 2) * orderedCompositionSum b (ν + 2) p) :=
        mul_le_mul_of_nonneg_left hr (pow_nonneg hd _)
      _ = C₁ * ∑ ν ∈ Finset.range (p - 1),
          Λ ^ (ν + 2) * orderedCompositionSum bw (ν + 2) p := by
        rw [← mul_assoc, mul_comm (d ^ p) C₁, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ν _
        rw [show orderedCompositionSum bw (ν + 2) p =
          d ^ p * orderedCompositionSum b (ν + 2) p from orderedCompositionSum_scale b d _ _]
        ring
      _ ≤ C₁ * S p := by
        apply mul_le_mul_of_nonneg_left _ hC₁
        apply Finset.sum_le_sum
        intro ν _
        exact mul_le_mul_of_nonneg_left
          (orderedCompositionSum_mono hbw _ _ (fun j _ _ => hbw_le j)) (pow_nonneg hΛ₀ _)
  have harec (p : ℕ) (hp : 0 < p) : a p ≤ D * a (p - 1) + D * S p := by
    have habs := cauchyRadius_absorb hinner (mul_nonneg hCpos.le hε) hCpos.le
      hsmall hN hzero hfinite hweighted hrec hp
    have hDC : 2 * E * C ≤ D := by
      dsimp [D]
      nlinarith only [mul_nonneg hE.le hC₁]
    have hDC₁ : 2 * E * C₁ ≤ D := by
      dsimp [D]
      nlinarith only [mul_nonneg hE.le hCpos.le]
    refine habs.trans ?_
    calc
      2 * E * (C * a (p - 1) + C₁ * S p) =
          (2 * E * C) * a (p - 1) + (2 * E * C₁) * S p := by ring
      _ ≤ D * a (p - 1) + D * S p :=
        add_le_add (mul_le_mul_of_nonneg_right hDC (ha _)) (mul_le_mul_of_nonneg_right hDC₁ (hS _))
  have hbound (p : ℕ) : a p ≤ (C₀ * ε) * K ^ p := by
    refine (hmajorant a ha hεη harec p).trans ?_
    exact mul_le_mul_of_nonneg_right hinitial (pow_nonneg (zero_le_one.trans hK) _)
  exact factorial_bound_of_cauchyRadiusCoefficient hinner hzero hfinite hbound

end Schauder.Analyticity
