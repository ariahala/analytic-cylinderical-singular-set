import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularGluing

/-! # Frozen profiles from comparison on a common annular base ball -/

namespace Schauder.Analyticity

open Metric Set Filter
open scoped ContDiff Topology ENNReal

variable {n d : ℕ} {E B : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- At equal radii, the point directly above the second center lies in both
physical balls if the spine separation is smaller than the ball radius. -/
theorem mem_sameRadius_physicalAnnularBaseBall_inter {y z : Vec n} {ρ : ℝ}
    (hρ : 0 < ρ) (h : dist y z < ρ / 8) :
    ((ρ, z) : Point n) ∈ physicalAnnularBaseBall (ρ, y) ∩ physicalAnnularBaseBall (ρ, z) := by
  have h8 : 0 < ρ / 8 := by positivity
  refine ⟨?_, mem_ball_self h8⟩
  change dist ((ρ, z) : Point n) (ρ, y) < ρ / 8
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm z y]
  exact h

omit [NormedSpace ℝ E] in
/-- Uniform near-pair bounds extend to the whole spine ball by subdividing
the segment into 513 equal parts. The cost is independent of the ball radius. -/
theorem frozen_holder_on_ball_of_near {f : Vec n → E} {τ σ K : ℝ}
    (hτ : 0 < τ) (hσ : 0 ≤ σ) (hK : 0 ≤ K)
    (hnear : ∀ y ∈ ball (0 : Vec n) τ, ∀ z ∈ ball (0 : Vec n) τ,
      dist y z < τ / 256 → ‖f y - f z‖ ≤ K * (16 * dist y z) ^ σ) :
    ∀ y ∈ ball (0 : Vec n) τ, ∀ z ∈ ball (0 : Vec n) τ,
      ‖f y - f z‖ ≤ (513 * K) * dist y z ^ σ := by
  intro y hy z hz
  have hyz : dist y z < 2 * τ := by
    have hy' := mem_ball.mp hy
    have hz' := mem_ball.mp hz
    have ht := dist_triangle y (0 : Vec n) z
    rw [dist_comm (0 : Vec n) z] at ht
    linarith only [hy', hz', ht]
  let p (i : ℕ) := AffineMap.lineMap y z ((i : ℝ) / 513)
  have hmem (i : ℕ) (hi : i ≤ 513) : p i ∈ ball (0 : Vec n) τ := by
    apply (convex_ball (0 : Vec n) τ).lineMap_mem hy hz
    have hi' : (i : ℝ) ≤ 513 := by exact_mod_cast hi
    exact ⟨by positivity, (div_le_one (by norm_num)).mpr hi'⟩
  have hstep (i : ℕ) : dist (p i) (p (i + 1)) = (1 / 513) * dist y z := by
    dsimp only [p]
    rw [dist_lineMap_lineMap, Real.dist_eq]
    have hsub : (i : ℝ) / 513 - ((i + 1 : ℕ) : ℝ) / 513 = -(1 / 513) := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hsub, abs_neg, abs_of_nonneg (by norm_num)]
  have hstep_le (i : ℕ) : 16 * dist (p i) (p (i+1)) ≤ dist y z := by
    rw [hstep]
    linarith only [dist_nonneg (x := y) (y := z)]
  have hstep_lt (i : ℕ) : dist (p i) (p (i+1)) < τ / 256 := by
    rw [hstep]
    linarith only [hyz, hτ]
  have hbound (i : ℕ) (hi : i ≤ 513) :
      ‖f (p 0) - f (p i)‖ ≤ (i : ℝ) * (K * dist y z ^ σ) := by
    induction i with
    | zero => simp only [sub_self, norm_zero, Nat.cast_zero, zero_mul, le_refl]
    | succ i ih =>
      have hil : i ≤ 513 := (Nat.le_succ i).trans hi
      have hs := hnear _ (hmem i hil) _ (hmem (i+1) hi) (hstep_lt i)
      have hs' := hs.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg (by norm_num) dist_nonneg) (hstep_le i) hσ) hK)
      calc
        _ ≤ ‖f (p 0) - f (p i)‖ + ‖f (p i) - f (p (i+1))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (i : ℝ) * (K * dist y z ^ σ) + K * dist y z ^ σ := add_le_add (ih hil) hs'
        _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]
  have h0 : p 0 = y := by norm_num [p]
  have h513 : p 513 = z := by norm_num [p]
  simpa only [h0, h513, Nat.cast_ofNat, mul_assoc] using hbound 513 le_rfl

/-- At one common point of two annuli of equal radii, the two local solved
heights and labels are the same. Zeroth-order estimates there compare the
two frozen height profiles and link labels. -/
theorem frozenHeight_label_le_of_common_annularValues
    {g g' : Point n → Vec d × B} {w w' : Point n → E}
    {χ χ' : E} {b b' : B} {a a' : Vec d} {L L' : Vec n →L[ℝ] Vec d}
    {e e' : Point n} {M M' α : ℝ}
    (he : e ∈ ball ((1, 0) : Point n) (1/8))
    (he' : e' ∈ ball ((1, 0) : Point n) (1/8)) (hr : e.1 = 1) (hr' : e'.1 = 1)
    (hw : w e = w' e') (hg : (g e).2 = (g' e').2)
    (h : WeightedNormalizedSliceBounds (fun p => (L p.2 + p.1 • a, b)) g
      (fun p => p.1 • χ) w α M)
    (h' : WeightedNormalizedSliceBounds (fun p => (L' p.2 + p.1 • a', b')) g'
      (fun p => p.1 • χ') w' α M') :
    ‖χ - χ'‖ ≤ M + M' ∧ ‖b - b'‖ ≤ M + M' := by
  have hw₀ : ‖w e - χ‖ ≤ M := by
    simpa only [pow_zero, one_smul, norm_iteratedFDeriv_zero, hr, inv_one] using
      (h.1 0 (Nat.zero_le 2)).1 e he
  have hw₁ : ‖w' e' - χ'‖ ≤ M' := by
    simpa only [pow_zero, one_smul, norm_iteratedFDeriv_zero, hr', inv_one] using
      (h'.1 0 (Nat.zero_le 2)).1 e' he'
  have hg₀ : ‖(g e).2 - b‖ ≤ M := by
    simpa only [pow_zero, one_smul, norm_iteratedFDeriv_zero] using
      (h.2.1 0 (Nat.zero_le 2)).1 e he
  have hg₁ : ‖(g' e').2 - b'‖ ≤ M' := by
    simpa only [pow_zero, one_smul, norm_iteratedFDeriv_zero] using
      (h'.2.1 0 (Nat.zero_le 2)).1 e' he'
  refine ⟨?_, ?_⟩
  · rw [← hw] at hw₁
    exact (norm_sub_le_norm_sub_add_norm_sub χ (w e) χ').trans (add_le_add ((norm_sub_rev χ (w e)).trans_le hw₀) hw₁)
  · rw [← hg] at hg₁
    exact (norm_sub_le_norm_sub_add_norm_sub b (g e).2 b').trans (add_le_add ((norm_sub_rev b (g e).2).trans_le hg₀) hg₁)

end Schauder.Analyticity
