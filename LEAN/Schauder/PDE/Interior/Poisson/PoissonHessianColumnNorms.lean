import Schauder.PDE.Interior.Poisson.PoissonOrthonormalColumnAssembly

namespace Schauder

open Set
open scoped BigOperators ENNReal NNReal

/-- Uniform and Hölder bounds on the flipped orthonormal columns control the
full Hessian in operator norm, with a loss of at most the basis cardinality. -/
theorem poisson_hessian_norm_and_holder_of_column_bounds
    {ι E V : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : OrthonormalBasis ι ℝ E) (H : E → (E →L[ℝ] (E →L[ℝ] V)))
    (s : Set E) (α M K : ℝ≥0)
    (hM : ∀ i x, x ∈ s → ‖(H x).flip (b i)‖ ≤ (M : ℝ))
    (hK : ∀ i, HolderOnWith K α (fun x => (H x).flip (b i)) s) :
    (∀ x ∈ s, ‖H x‖ ≤ (Fintype.card ι : ℝ) * (M : ℝ)) ∧
      HolderOnWith ((Fintype.card ι : ℝ≥0) * K) α H s := by
  classical
  let c : ℝ≥0 := Fintype.card ι
  have hnorm (Q : E →L[ℝ] (E →L[ℝ] V)) (B : ℝ) (hB : 0 ≤ B)
      (hcol : ∀ i, ‖Q.flip (b i)‖ ≤ B) :
      ‖Q‖ ≤ (c : ℝ) * B := by
    have hcB : 0 ≤ (c : ℝ) * B := mul_nonneg c.coe_nonneg hB
    apply ContinuousLinearMap.opNorm_le_bound _ hcB
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hcB (norm_nonneg v))
    intro w
    have hw : (∑ i, inner ℝ (b i) w • b i) = w := by
      simpa only [b.repr_apply_apply] using b.sum_repr w
    have hexpand : Q v w = ∑ i, inner ℝ (b i) w • Q v (b i) := by
      calc
        Q v w = Q v (∑ i, inner ℝ (b i) w • b i) := congrArg (Q v) hw.symm
        _ = ∑ i, inner ℝ (b i) w • Q v (b i) := by
          rw [map_sum]
          simp only [map_smul]
    have hentry (i : ι) : ‖Q v (b i)‖ ≤ B * ‖v‖ := by
      change ‖Q.flip (b i) v‖ ≤ B * ‖v‖
      exact ((Q.flip (b i)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hcol i) (norm_nonneg v))
    calc
      ‖Q v w‖ = ‖∑ i, inner ℝ (b i) w • Q v (b i)‖ := congrArg norm hexpand
      _ ≤ ∑ i, ‖inner ℝ (b i) w • Q v (b i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, ‖w‖ * (B * ‖v‖) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : |inner ℝ (b i) w| ≤ ‖w‖ := by
          simpa only [b.orthonormal.norm_eq_one i, one_mul] using
            abs_real_inner_le_norm (b i) w
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hi (hentry i) (norm_nonneg _) (norm_nonneg _)
      _ = ((c : ℝ) * B * ‖v‖) * ‖w‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c, NNReal.coe_natCast]
        ring
  refine ⟨?_, ?_⟩
  · intro x hx
    simpa only [c, NNReal.coe_natCast] using
      hnorm (H x) (M : ℝ) M.coe_nonneg (fun i => hM i x hx)
  · intro x hx y hy
    let t : ℝ≥0∞ := (K : ℝ≥0∞) * edist x y ^ (α : ℝ)
    change edist (H x) (H y) ≤ ((c * K : ℝ≥0) : ℝ≥0∞) * edist x y ^ (α : ℝ)
    rw [ENNReal.coe_mul, mul_assoc]
    change edist (H x) (H y) ≤ (c : ℝ≥0∞) * t
    by_cases ht : t = ⊤
    · by_cases hc : c = 0
      · have hcard : Fintype.card ι = 0 := by
          simpa only [c, Nat.cast_eq_zero] using hc
        have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
        have hz := hnorm (H x - H y) 0 le_rfl (fun i => (hempty.false i).elim)
        rw [mul_zero] at hz
        rw [edist_dist, dist_eq_norm, hc, ENNReal.coe_zero, zero_mul]
        simpa only [ENNReal.ofReal_zero] using ENNReal.ofReal_le_ofReal hz
      · have hc' : (c : ℝ≥0∞) ≠ 0 := by
          intro h
          exact hc (by simpa using congrArg ENNReal.toNNReal h)
        simpa only [ht, ENNReal.mul_top hc'] using
          (le_top : edist (H x) (H y) ≤ ⊤)
    · have hcol (i : ι) : ‖(H x - H y).flip (b i)‖ ≤ t.toReal := by
        have hi : edist ((H x).flip (b i)) ((H y).flip (b i)) ≤ t :=
          hK i x hx y hy
        have hreal := ENNReal.toReal_mono ht hi
        rw [edist_dist, dist_eq_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
        have hflip : (H x - H y).flip (b i) =
            (H x).flip (b i) - (H y).flip (b i) := by
          apply ContinuousLinearMap.ext
          intro v
          rfl
        simpa only [hflip] using hreal
      calc
        edist (H x) (H y) = ENNReal.ofReal ‖H x - H y‖ := by rw [edist_dist, dist_eq_norm]
        _ ≤ ENNReal.ofReal ((c : ℝ) * t.toReal) :=
          ENNReal.ofReal_le_ofReal (hnorm (H x - H y) t.toReal ENNReal.toReal_nonneg hcol)
        _ = (c : ℝ≥0∞) * t := by
          rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_toReal ht]

end Schauder
