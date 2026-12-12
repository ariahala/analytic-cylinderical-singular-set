import Schauder.PDE.Interior.Poisson.InteriorPoissonPrimitiveBounds
import Schauder.PDE.Interior.Poisson.InteriorPoissonPrimitiveWeakIdentity
import Schauder.PDE.Interior.InteriorWeakDivergenceSchauder

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal

private theorem poisson_firstGradient_primitive_eq {d m : ℕ}
    (e : Vec d) (F : Vec d → Vec m) (x : Vec d) :
    (∫ s in (0 : ℝ)..⟪x, e⟫_ℝ, F (x - ⟪x, e⟫_ℝ • e + s • e)) =
      ⟪x, e⟫_ℝ • (∫ s in (0 : ℝ)..1, F (x - ((1 - s) * ⟪x, e⟫_ℝ) • e)) := by
  let a : ℝ := ⟪x, e⟫_ℝ
  let f (s : ℝ) := F (x - a • e + s • e)
  change (∫ s in (0 : ℝ)..a, f s) =
    a • (∫ s in (0 : ℝ)..1, F (x - ((1 - s) * a) • e))
  by_cases ha : a = 0
  · simp only [ha, intervalIntegral.integral_same, zero_smul]
  have hline (s : ℝ) : F (x - ((1 - s) * a) • e) = f (a * s) := by
    dsimp only [f]
    congr 1
    rw [sub_mul, one_mul, sub_smul, mul_comm s a]
    abel
  simp_rw [hline]
  have hscale : (∫ s in (0 : ℝ)..1, f (a * s)) =
      a⁻¹ • (∫ s in (0 : ℝ)..a, f s) := by
    simpa only [mul_zero, mul_one] using
      (intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ)) f ha)
  rw [hscale, smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- The interior first-gradient estimate for weak Poisson solutions, with a
constant independent of the Euclidean target dimension. -/
theorem interior_weak_poisson_first_gradient
    (d : ℕ) (α : ℝ≥0) (hd : 1 ≤ d) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (u F : Vec d → Vec m) (M L K : ℝ≥0),
      let B₁ : Set (Vec d) := Metric.ball 0 1
      let Bhalf : Set (Vec d) := Metric.ball 0 (1 / 2)
      AEStronglyMeasurable u (volume.restrict B₁) →
      (∀ᵐ x ∂volume.restrict B₁, ‖u x‖ ≤ (M : ℝ)) →
      (∀ x ∈ B₁, ‖F x‖ ≤ (L : ℝ)) →
      HolderOnWith K α F B₁ →
      (∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B₁ →
        let e : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
        (∫ x in B₁, (∑ i : Fin d,
          fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i)) • u x) =
          ∫ x in B₁, φ x • F x) →
      ∃ v : Vec d → Vec m,
        v =ᵐ[volume.restrict Bhalf] u ∧ ContDiffOn ℝ 1 v Bhalf ∧
          (∀ x ∈ Bhalf, ‖fderiv ℝ v x‖ ≤ (↑(C * (M + L + K)) : ℝ)) ∧
          HolderOnWith (C * (M + L + K)) α (fderiv ℝ v) Bhalf := by
  obtain ⟨C₀, hdiv⟩ := interior_schauder_weak_divergence d α hd hα hα₁
  let C : ℝ≥0 := C₀ * 3
  refine ⟨C, ?_⟩
  intro m u F M L K B₁ Bhalf hu hM hL hF htest
  let e : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
  let j : Fin d := ⟨0, Nat.lt_of_succ_le hd⟩
  have he : ‖e j‖ = 1 := e.orthonormal.norm_eq_one j
  let P (x : Vec d) : Vec m :=
    ⟪x, e j⟫_ℝ • (∫ s in (0 : ℝ)..1, F (x - ((1 - s) * ⟪x, e j⟫_ℝ) • e j))
  have hP (x : Vec d) :
      (∫ s in (0 : ℝ)..⟪x, e j⟫_ℝ, F (x - ⟪x, e j⟫_ℝ • e j + s • e j)) = P x :=
    poisson_firstGradient_primitive_eq (e j) F x
  have hPbounds : (∀ x ∈ B₁, ‖P x‖ ≤ (L : ℝ)) ∧
      HolderOnWith (2 * L + K) α P B₁ :=
    poisson_directionalPrimitive_unitBall_bounds (e j) he F L K α hα hα₁ hL hF
  let A (i : Fin d) (x : Vec d) : Vec m := if i = j then P x else 0
  have hAj (x : Vec d) : A j x = P x := if_pos rfl
  have hAoff {i : Fin d} (hi : i ≠ j) (x : Vec d) : A i x = 0 := if_neg hi
  have hAsize (i : Fin d) (x : Vec d) (hx : x ∈ B₁) : ‖A i x‖ ≤ (L : ℝ) := by
    by_cases hi : i = j
    · subst i
      rw [hAj]
      exact hPbounds.1 x hx
    · rw [hAoff hi, norm_zero]
      exact L.coe_nonneg
  have hAholder (i : Fin d) : HolderOnWith (2 * L + K) α (A i) B₁ := by
    by_cases hi : i = j
    · subst i
      rw [show A j = P from funext hAj]
      exact hPbounds.2
    · intro x hx y hy
      rw [hAoff hi x, hAoff hi y, edist_self]
      exact zero_le
  have hweak : UnitBallWeakDivergence u A := by
    change ∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B₁ →
      (∫ x in B₁, (∑ i : Fin d,
        fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i)) • u x) =
          -∑ i : Fin d, ∫ x in B₁, fderiv ℝ φ x (e i) • A i x
    intro φ hφ hφk hφB
    have hsum :
        (∑ i : Fin d, ∫ x in B₁, fderiv ℝ φ x (e i) • A i x) =
          ∫ x in B₁, fderiv ℝ φ x (e j) • A j x := by
      apply Finset.sum_eq_single j
      · intro i _ hi
        simp only [hAoff hi, smul_zero, integral_zero]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    have hprim : (∫ x in B₁, fderiv ℝ φ x (e j) • P x) =
        -(∫ x in B₁, φ x • F x) := by
      simpa only [hP] using
        (poisson_directionalPrimitive_unitBall_weak_identity
          (e j) he F L K α hα hα₁ hL hF φ hφ hφk hφB)
    rw [hsum]
    simpa only [hAj, hprim, neg_neg] using htest φ hφ hφk hφB
  unfold UnitBallWeakDivergence at hweak
  obtain ⟨v, hvu, hvreg, hvsize, hvholder⟩ :=
    hdiv m u A M L (2 * L + K) hu hM hAholder hAsize hweak
  have hsub : Bhalf ⊆ Metric.ball (0 : Vec d) (3 / 4) :=
    Metric.ball_subset_ball (by norm_num)
  let T : ℝ≥0 := M + L + K
  have hLT : L ≤ T :=
    (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)
  have hscale : C₀ * (M + L + (2 * L + K)) ≤ C * T := by
    change C₀ * (M + L + (2 * L + K)) ≤ (C₀ * 3) * T
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ zero_le
    calc
      M + L + (2 * L + K) = (L + L) + T := by dsimp only [T]; ring
      _ ≤ (T + T) + T := add_le_add (add_le_add hLT hLT) le_rfl
      _ = 3 * T := by ring
  refine ⟨v, hvu.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
    hvreg.mono hsub, ?_, ?_⟩
  · intro x hx
    exact (hvsize x (hsub hx)).trans (NNReal.coe_le_coe.mpr hscale)
  · intro x hx y hy
    exact (hvholder x (hsub hx) y (hsub hy)).trans
      (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr hscale) zero_le)

end Schauder
