import Schauder.PDE.Interior.Poisson.InteriorPoissonDirectionalSchauder

namespace Schauder

open Set
open scoped BigOperators ContDiff ENNReal NNReal

/-- Derivatives of the columns in a finite orthonormal basis assemble into the
derivative of the operator-valued map, with a loss of at most the basis cardinality. -/
theorem contDiffOn_clm_of_orthonormal_column_derivatives
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis ι ℝ E) (U : Set E) (hU : IsOpen U)
    (G : E → (E →L[ℝ] F)) (D : ι → E → (E →L[ℝ] F))
    (α A K : ℝ≥0) (hα : 0 < α)
    (hD : ∀ i x, x ∈ U → HasFDerivAt (fun y => G y (b i)) (D i x) x)
    (hA : ∀ i x, x ∈ U → ‖D i x‖ ≤ (A : ℝ))
    (hK : ∀ i, HolderOnWith K α (D i) U) :
    ContDiffOn ℝ 1 G U ∧
      (∀ x ∈ U, ‖fderiv ℝ G x‖ ≤ (Fintype.card ι : ℝ) * (A : ℝ)) ∧
      HolderOnWith ((Fintype.card ι : ℝ≥0) * K) α (fderiv ℝ G) U := by
  classical
  let c : ℝ≥0 := Fintype.card ι
  let L (a : ι → F) : E →ₗ[ℝ] F :=
    { toFun := fun v => ∑ i, inner ℝ (b i) v • a i
      map_add' := by
        intro v w
        simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r v
        simp only [RingHom.id_apply, inner_smul_right, mul_smul, Finset.smul_sum] }
  have hL (a : ι → F) (v : E) :
      ‖L a v‖ ≤ ((c : ℝ) * ‖a‖) * ‖v‖ := by
    calc
      ‖L a v‖ ≤ ∑ i, ‖inner ℝ (b i) v • a i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, ‖v‖ * ‖a‖ := by
        apply Finset.sum_le_sum
        intro i _
        have hi : |inner ℝ (b i) v| ≤ ‖v‖ := by
          simpa only [b.orthonormal.norm_eq_one i, one_mul] using
            abs_real_inner_le_norm (b i) v
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hi (norm_le_pi_norm a i) (norm_nonneg _) (norm_nonneg _)
      _ = ((c : ℝ) * ‖a‖) * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c, NNReal.coe_natCast]
        ring
  let S (a : ι → F) : E →L[ℝ] F :=
    (L a).mkContinuous ((c : ℝ) * ‖a‖) (hL a)
  have hS (a : ι → F) : ‖S a‖ ≤ (c : ℝ) * ‖a‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg c.coe_nonneg (norm_nonneg _)) (hL a)
  let R₀ : (ι → F) →ₗ[ℝ] (E →L[ℝ] F) :=
    { toFun := S
      map_add' := by
        intro a a'
        apply ContinuousLinearMap.ext
        intro v
        change (∑ i, inner ℝ (b i) v • (a i + a' i)) =
          (∑ i, inner ℝ (b i) v • a i) + ∑ i, inner ℝ (b i) v • a' i
        simp only [smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        apply ContinuousLinearMap.ext
        intro v
        change (∑ i, inner ℝ (b i) v • (r • a i)) =
          r • ∑ i, inner ℝ (b i) v • a i
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _ }
  let R : (ι → F) →L[ℝ] (E →L[ℝ] F) := R₀.mkContinuous (c : ℝ) hS
  have hR (a : ι → F) : ‖R a‖ ≤ (c : ℝ) * ‖a‖ := hS a

  let P (x : E) : ι → F := fun i => G x (b i)
  have hG : (fun x => R (P x)) = G := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    change (∑ i, inner ℝ (b i) v • G x (b i)) = G x v
    have hv : (∑ i, inner ℝ (b i) v • b i) = v := by
      simpa only [b.repr_apply_apply] using b.sum_repr v
    calc
      (∑ i, inner ℝ (b i) v • G x (b i)) =
          G x (∑ i, inner ℝ (b i) v • b i) := by
        rw [map_sum]
        simp only [map_smul]
      _ = G x v := congrArg (G x) hv

  let T (x : E) : E →L[ℝ] (E →L[ℝ] F) :=
    R.comp (ContinuousLinearMap.pi (fun i => D i x))
  have hT (x : E) (hx : x ∈ U) : HasFDerivAt G (T x) x := by
    have hP : HasFDerivAt P (ContinuousLinearMap.pi (fun i => D i x)) x := by
      apply hasFDerivAt_pi''
      intro i
      exact hD i x hx
    rw [← hG]
    exact R.hasFDerivAt.comp x hP
  have hf (x : E) (hx : x ∈ U) : fderiv ℝ G x = T x := (hT x hx).fderiv

  have hassemble (Q : ι → E →L[ℝ] F) (B : ℝ) (hB : 0 ≤ B)
      (hQ : ∀ i, ‖Q i‖ ≤ B) :
      ‖R.comp (ContinuousLinearMap.pi Q)‖ ≤ (c : ℝ) * B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg c.coe_nonneg hB)
    intro v
    change ‖R (fun i => Q i v)‖ ≤ ((c : ℝ) * B) * ‖v‖
    have hprod : ‖fun i => Q i v‖ ≤ B * ‖v‖ := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg v))).2
      intro i
      exact ((Q i).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hQ i) (norm_nonneg v))
    calc
      ‖R (fun i => Q i v)‖ ≤ (c : ℝ) * ‖fun i => Q i v‖ := hR _
      _ ≤ (c : ℝ) * (B * ‖v‖) := mul_le_mul_of_nonneg_left hprod c.coe_nonneg
      _ = ((c : ℝ) * B) * ‖v‖ := (mul_assoc _ _ _).symm

  have hsub (x y : E) :
      T x - T y = R.comp (ContinuousLinearMap.pi (fun i => D i x - D i y)) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (R.map_sub (fun i => D i x v) (fun i => D i y v)).symm
  have hincr (x y : E) (B : ℝ) (hB : 0 ≤ B)
      (hcol : ∀ i, ‖D i x - D i y‖ ≤ B) :
      ‖T x - T y‖ ≤ (c : ℝ) * B := by
    rw [hsub]
    exact hassemble _ B hB hcol

  have hhold : HolderOnWith (c * K) α (fderiv ℝ G) U := by
    intro x hx y hy
    rw [hf x hx, hf y hy]
    let t : ℝ≥0∞ := (K : ℝ≥0∞) * edist x y ^ (α : ℝ)
    change edist (T x) (T y) ≤ ((c * K : ℝ≥0) : ℝ≥0∞) * edist x y ^ (α : ℝ)
    rw [ENNReal.coe_mul, mul_assoc]
    change edist (T x) (T y) ≤ (c : ℝ≥0∞) * t
    by_cases ht : t = ⊤
    · by_cases hc : c = 0
      · have hcard : Fintype.card ι = 0 := by
          simpa only [c, Nat.cast_eq_zero] using hc
        have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
        have hz := hincr x y 0 le_rfl (fun i => (hempty.false i).elim)
        rw [mul_zero] at hz
        rw [edist_dist, dist_eq_norm, hc, ENNReal.coe_zero, zero_mul]
        simpa only [ENNReal.ofReal_zero] using ENNReal.ofReal_le_ofReal hz
      · have hc' : (c : ℝ≥0∞) ≠ 0 := by
          intro h
          exact hc (by simpa using congrArg ENNReal.toNNReal h)
        simpa only [ht, ENNReal.mul_top hc'] using
          (le_top : edist (T x) (T y) ≤ ⊤)
    · have hcol (i : ι) : ‖D i x - D i y‖ ≤ t.toReal := by
        have hi : edist (D i x) (D i y) ≤ t := hK i x hx y hy
        have hreal := ENNReal.toReal_mono ht hi
        rw [edist_dist, dist_eq_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
        exact hreal
      calc
        edist (T x) (T y) = ENNReal.ofReal ‖T x - T y‖ := by rw [edist_dist, dist_eq_norm]
        _ ≤ ENNReal.ofReal ((c : ℝ) * t.toReal) :=
          ENNReal.ofReal_le_ofReal (hincr x y t.toReal ENNReal.toReal_nonneg hcol)
        _ = (c : ℝ≥0∞) * t := by
          rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_toReal ht]

  have hdiff : DifferentiableOn ℝ G U :=
    fun x hx => (hT x hx).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (fderiv ℝ G) U := by
    first
    | exact hhold.continuousOn (ne_of_gt hα)
    | exact hhold.continuousOn hα
  have hC1 : ContDiffOn ℝ (0 + 1) G U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      ⟨hdiff, by simp, contDiffOn_zero.mpr hcont⟩
  refine ⟨hC1, ?_, hhold⟩
  intro x hx
  rw [hf x hx]
  simpa only [T, c, NNReal.coe_natCast] using
    hassemble (fun i => D i x) (A : ℝ) A.coe_nonneg (fun i => hA i x hx)

end Schauder
