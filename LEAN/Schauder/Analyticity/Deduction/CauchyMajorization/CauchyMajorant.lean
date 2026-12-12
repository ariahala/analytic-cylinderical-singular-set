import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scalar Cauchy majorant

The sums over positive ordered compositions can be calculated recursively by
choosing the first part. We compare the recurrence with a geometric sequence
times a summable weight. In particular, the bound is uniform as the initial
coefficient tends to zero.
-/

namespace Schauder.Analyticity

open Finset
open scoped BigOperators

/-- Sum of the products of `a` over ordered compositions of `p` into `ν`
positive parts. In the recursive term, the first part is `i + 1`. -/
noncomputable def orderedCompositionSum (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, p => if p = 0 then 1 else 0
  | 1, p => if p = 0 then 0 else a p
  | ν + 2, p =>
      ∑ i ∈ range (p - 1), a (i + 1) * orderedCompositionSum a (ν + 1) (p - (i + 1))

/-- Products of nonnegative input coefficients give nonnegative composition sums. -/
theorem orderedCompositionSum_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ∀ ν p, 0 ≤ orderedCompositionSum a ν p
  | 0, p => by simp [orderedCompositionSum]; split <;> norm_num
  | 1, p => by
      rw [orderedCompositionSum]
      split
      · exact le_rfl
      · exact ha p
  | ν + 2, p => by
      rw [orderedCompositionSum]
      exact sum_nonneg fun i _ =>
        mul_nonneg (ha _) (orderedCompositionSum_nonneg ha (ν + 1) _)

/-- Reweighting the input at order `j` by `d ^ j` reweights each composition
of `p` by the common factor `d ^ p`. -/
theorem orderedCompositionSum_scale (a : ℕ → ℝ) (d : ℝ) :
    ∀ ν p, orderedCompositionSum (fun j => d ^ j * a j) ν p =
      d ^ p * orderedCompositionSum a ν p
  | 0, p => by
      by_cases hp : p = 0 <;> simp [orderedCompositionSum, hp]
  | 1, p => by
      by_cases hp : p = 0 <;> simp [orderedCompositionSum, hp]
  | ν + 2, p => by
      simp only [orderedCompositionSum, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_range] at hi
      have hsum : i + 1 + (p - (i + 1)) = p := by omega
      have hd : d ^ (i + 1) * d ^ (p - (i + 1)) = d ^ p := by
        rw [← pow_add, hsum]
      rw [orderedCompositionSum_scale a d (ν + 1), ← hd]
      ring

/-- The composition sum is increasing in the positive-order coefficients
through order `p` when the smaller coefficients are nonnegative. -/
theorem orderedCompositionSum_mono {a b : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ∀ ν p, (∀ j, 0 < j → j ≤ p → a j ≤ b j) →
      orderedCompositionSum a ν p ≤ orderedCompositionSum b ν p
  | 0, p, _ => by exact le_rfl
  | 1, p, h => by
      by_cases hp : p = 0
      · simp [orderedCompositionSum, hp]
      · simpa [orderedCompositionSum, hp] using h p (by omega) le_rfl
  | ν + 2, p, h => by
      simp only [orderedCompositionSum]
      apply sum_le_sum
      intro i hi
      simp only [mem_range] at hi
      have hab := h (i + 1) (by omega) (by omega)
      exact mul_le_mul hab
        (orderedCompositionSum_mono ha (ν + 1) (p - (i + 1)) fun j hj hjp =>
          h j hj (hjp.trans (Nat.sub_le ..)))
        (orderedCompositionSum_nonneg ha _ _)
        ((ha _).trans hab)

private noncomputable def majorantWeight (p : ℕ) : ℝ :=
  2 / (((p : ℝ) + 1) * ((p : ℝ) + 2))

private theorem majorantWeight_nonneg (p : ℕ) : 0 ≤ majorantWeight p := by
  unfold majorantWeight
  positivity

private theorem majorantWeight_zero : majorantWeight 0 = 1 := by
  norm_num [majorantWeight]

private theorem majorantWeight_le_one (p : ℕ) : majorantWeight p ≤ 1 := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  apply (div_le_iff₀ (by positivity)).2
  nlinarith

private theorem majorantWeight_le_mul_of_le {p j : ℕ} (h : p ≤ 2 * j + 1) :
    majorantWeight j ≤ 4 * majorantWeight p := by
  have h' : (p : ℝ) ≤ 2 * j + 1 := by exact_mod_cast h
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hprod :
      ((p : ℝ) + 1) * ((p : ℝ) + 2) ≤ (2 * ((j : ℝ) + 1)) * (2 * ((j : ℝ) + 2)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  unfold majorantWeight
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

private theorem sum_majorantWeight_succ (n : ℕ) :
    (∑ i ∈ range n, majorantWeight (i + 1)) = 1 - 2 / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [sum_range_succ, ih, majorantWeight]
      push_cast
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
      have h₃ : (n : ℝ) + 3 ≠ 0 := by positivity
      ring_nf
      field_simp [h₂, h₃]
      ring

private theorem sum_majorantWeight_le (n : ℕ) :
    (∑ i ∈ range n, majorantWeight (i + 1)) ≤ 1 := by
  rw [sum_majorantWeight_succ]
  exact sub_le_self _ (by positivity)

private theorem majorantWeight_convolution (p : ℕ) :
    (∑ i ∈ range (p - 1), majorantWeight (i + 1) * majorantWeight (p - (i + 1))) ≤
      8 * majorantWeight p := by
  have hreflect :
      (∑ i ∈ range (p - 1), majorantWeight (p - (i + 1))) =
        ∑ i ∈ range (p - 1), majorantWeight (i + 1) := by
    rw [← sum_range_reflect (fun i => majorantWeight (i + 1)) (p - 1)]
    refine sum_congr rfl fun i hi => ?_
    congr 1
    simp only [mem_range] at hi
    omega
  calc
    _ ≤ ∑ i ∈ range (p - 1), 4 * majorantWeight p *
        (majorantWeight (i + 1) + majorantWeight (p - (i + 1))) := by
      apply sum_le_sum
      intro i hi
      simp only [mem_range] at hi
      have hleft := majorantWeight_nonneg (i + 1)
      have hright := majorantWeight_nonneg (p - (i + 1))
      have hp := majorantWeight_nonneg p
      by_cases h : p ≤ 2 * (i + 1)
      · have hb := majorantWeight_le_mul_of_le (p := p) (j := i + 1) (by omega)
        nlinarith [mul_nonneg hp hleft, mul_nonneg (sub_nonneg.mpr hb) hright]
      · have hb := majorantWeight_le_mul_of_le (p := p) (j := p - (i + 1)) (by omega)
        nlinarith [mul_nonneg hp hright, mul_nonneg (sub_nonneg.mpr hb) hleft]
    _ = 4 * majorantWeight p * (2 * ∑ i ∈ range (p - 1), majorantWeight (i + 1)) := by
      rw [← mul_sum, sum_add_distrib, hreflect, two_mul]
    _ ≤ _ := by
      nlinarith [mul_nonneg (majorantWeight_nonneg p)
        (sub_nonneg.mpr (sum_majorantWeight_le (p - 1)))]

private theorem orderedCompositionSum_step_le {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) {ν p : ℕ}
    (hfirst : ∀ j, 0 < j → j < p → a j ≤ A * K ^ j * majorantWeight j)
    (htail : ∀ j, 0 < j → j < p →
      orderedCompositionSum a (ν + 1) j ≤
        A ^ (ν + 1) * K ^ j * (8 : ℝ) ^ ν * majorantWeight j) :
    orderedCompositionSum a (ν + 2) p ≤
      A ^ (ν + 2) * K ^ p * (8 : ℝ) ^ (ν + 1) * majorantWeight p := by
  rw [orderedCompositionSum]
  calc
    _ ≤ ∑ i ∈ range (p - 1),
        (A * K ^ (i + 1) * majorantWeight (i + 1)) *
          (A ^ (ν + 1) * K ^ (p - (i + 1)) * (8 : ℝ) ^ ν *
            majorantWeight (p - (i + 1))) := by
      apply sum_le_sum
      intro i hi
      simp only [mem_range] at hi
      exact mul_le_mul (hfirst (i + 1) (by omega) (by omega))
        (htail (p - (i + 1)) (by omega) (by omega))
        (orderedCompositionSum_nonneg ha _ _)
        (mul_nonneg (mul_nonneg hA (pow_nonneg hK _)) (majorantWeight_nonneg _))
    _ = (A ^ (ν + 2) * K ^ p * (8 : ℝ) ^ ν) *
        ∑ i ∈ range (p - 1), majorantWeight (i + 1) * majorantWeight (p - (i + 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_range] at hi
      have hsum : i + 1 + (p - (i + 1)) = p := by omega
      have hKpow : K ^ (i + 1) * K ^ (p - (i + 1)) = K ^ p := by
        rw [← pow_add, hsum]
      rw [← hKpow, show A ^ (ν + 2) = A ^ (ν + 1) * A from pow_succ A (ν + 1)]
      ring
    _ ≤ (A ^ (ν + 2) * K ^ p * (8 : ℝ) ^ ν) * (8 * majorantWeight p) := by
      exact mul_le_mul_of_nonneg_left (majorantWeight_convolution p) (by positivity)
    _ = _ := by rw [pow_succ (8 : ℝ) ν]; ring

private theorem orderedCompositionSum_le {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (ν p : ℕ)
    (hb : ∀ j, 0 < j → j ≤ p → a j ≤ A * K ^ j * majorantWeight j) :
    orderedCompositionSum a (ν + 1) p ≤
      A ^ (ν + 1) * K ^ p * (8 : ℝ) ^ ν * majorantWeight p := by
  induction ν generalizing p with
  | zero =>
      simp only [Nat.zero_add, orderedCompositionSum, pow_one, pow_zero, mul_one]
      split
      · exact mul_nonneg (mul_nonneg hA (pow_nonneg hK _)) (majorantWeight_nonneg _)
      · exact hb p (by omega) le_rfl
  | succ ν ih =>
      exact orderedCompositionSum_step_le ha hA hK
        (fun j hj hjp => hb j hj hjp.le)
        (fun j _ hjp => ih j fun m hm hmj => hb m hm (hmj.trans hjp.le))

private theorem sum_geometric_le_two {q : ℝ} (hq₀ : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    (∑ i ∈ range n, q ^ i) ≤ 2 := by
  have hn : 0 ≤ ∑ i ∈ range n, q ^ i := sum_nonneg fun _ _ => pow_nonneg hq₀ _
  have htel := geom_sum_mul_of_le_one (show q ≤ 1 by linarith) n
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hq), pow_nonneg hq₀ n]

/-- Uniform geometric control of the scalar Cauchy recurrence, including the
case of zero initial coefficient. The index in the nonlinear sum is shifted
by two so that a summand indexed by `ν` has `ν + 2` positive parts. -/
theorem cauchy_majorant (C Λ : ℝ) (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) :
    ∃ η K : ℝ, 0 < η ∧ 1 ≤ K ∧
      ∀ a : ℕ → ℝ, (∀ p, 0 ≤ a p) → a 0 ≤ η →
        (∀ p, 0 < p → a p ≤ C * a (p - 1) + C *
          ∑ ν ∈ range (p - 1), Λ ^ (ν + 2) * orderedCompositionSum a (ν + 2) p) →
        ∀ p : ℕ, a p ≤ a 0 * K ^ p := by
  have hC₀ : 0 < C := by linarith
  have hΛ₀ : 0 < Λ := by linarith
  let K := 8 * C
  refine ⟨1 / (32 * C * Λ ^ 2), K, by positivity, by dsimp [K]; linarith, ?_⟩
  intro a ha hsmall hrec
  have ha₀ := ha 0
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hparameter : a 0 * (32 * C * Λ ^ 2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hsmall
  have hnonlinear : C * (8 * a 0 * Λ ^ 2) ≤ 1 / 4 := by linarith only [hparameter]
  let q := 8 * a 0 * Λ
  have hΛsq : Λ ≤ Λ ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hΛ) hΛ₀.le]
  have hCΛsq : Λ ^ 2 ≤ C * Λ ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right hC (sq_nonneg Λ)
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (hΛsq.trans hCΛsq) (show 0 ≤ 8 * a 0 by positivity)
    dsimp [q]
    linarith only [h, hnonlinear]
  have hweighted (p : ℕ) : a p ≤ a 0 * K ^ p * majorantWeight p := by
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      by_cases hp : p = 0
      · subst p
        rw [majorantWeight_zero, pow_zero, mul_one, mul_one]
      have hp₀ : 0 < p := by omega
      let M := a 0 * K ^ p * majorantWeight p
      change a p ≤ M
      have hM : 0 ≤ M :=
        mul_nonneg (mul_nonneg (ha 0) (pow_nonneg hK _)) (majorantWeight_nonneg _)
      have hlinear : C * a (p - 1) ≤ M / 2 := by
        have hw := majorantWeight_le_mul_of_le (p := p) (j := p - 1) (by omega)
        calc
          _ ≤ C * (a 0 * K ^ (p - 1) * majorantWeight (p - 1)) :=
            mul_le_mul_of_nonneg_left (ih _ (by omega)) hC₀.le
          _ ≤ C * (a 0 * K ^ (p - 1) * (4 * majorantWeight p)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hw (mul_nonneg ha₀ (pow_nonneg hK _))) hC₀.le
          _ = M / 2 := by
            have hkEq : K ^ p = K ^ (p - 1) * (8 * C) := by
              conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
            dsimp only [M]
            rw [hkEq]
            ring
      have hsum : (∑ ν ∈ range (p - 1), Λ ^ (ν + 2) * orderedCompositionSum a (ν + 2) p) ≤
          (8 * a 0 * Λ ^ 2) * M * (∑ ν ∈ range (p - 1), q ^ ν) := by
        rw [mul_sum]
        apply sum_le_sum
        intro ν _
        have hpiece := orderedCompositionSum_step_le ha (ha 0) hK (ν := ν) (p := p)
          (fun j _ hjp => ih j hjp)
          (fun j _ hjp => orderedCompositionSum_le ha (ha 0) hK ν j
            fun m _ hmj => ih m (hmj.trans_lt hjp))
        calc
          _ ≤ Λ ^ (ν + 2) * (a 0 ^ (ν + 2) * K ^ p * (8 : ℝ) ^ (ν + 1) *
              majorantWeight p) := mul_le_mul_of_nonneg_left hpiece (by positivity)
          _ = _ := by
            dsimp only [M, q]
            rw [pow_add Λ ν 2, pow_add (a 0) ν 2, pow_succ (8 : ℝ) ν, mul_pow, mul_pow]
            ring
      have hquad : C * (∑ ν ∈ range (p - 1), Λ ^ (ν + 2) *
          orderedCompositionSum a (ν + 2) p) ≤ M / 2 := by
        calc
          _ ≤ C * ((8 * a 0 * Λ ^ 2) * M * (∑ ν ∈ range (p - 1), q ^ ν)) :=
            mul_le_mul_of_nonneg_left hsum hC₀.le
          _ ≤ C * ((8 * a 0 * Λ ^ 2) * M * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_geometric_le_two hq₀ hq _) (by positivity)) hC₀.le
          _ = (C * (8 * a 0 * Λ ^ 2)) * (M * 2) := by ring
          _ ≤ (1 / 4 : ℝ) * (M * 2) :=
            mul_le_mul_of_nonneg_right hnonlinear (by positivity)
          _ = M / 2 := by ring
      linarith only [hrec p hp₀, hlinear, hquad]
  intro p
  exact (hweighted p).trans <| by
    simpa using mul_le_mul_of_nonneg_left (majorantWeight_le_one p)
      (mul_nonneg (ha 0) (pow_nonneg hK _))

end Schauder.Analyticity
