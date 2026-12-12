import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The norm inequality and scalar comparison principle for the spine barrier. -/

namespace Schauder

open scoped ContDiff Laplacian InnerProductSpace RealInnerProductSpace Topology
open Set TauCeti

noncomputable section

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Smooth regularization of the norm, used in the comparison argument. -/
def superlinearRegularizedNorm (η : ℝ) (q : V → F) (x : V) : ℝ :=
  √(‖q x‖ ^ 2 + η ^ 2)

theorem contDiffAt_superlinearRegularizedNorm {η : ℝ} (hη : 0 < η) {q : V → F}
    {x : V} (hq : ContDiffAt ℝ 2 q x) :
    ContDiffAt ℝ 2 (superlinearRegularizedNorm η q) x :=
  ((hq.norm_sq ℝ).add contDiffAt_const).sqrt
    (show ‖q x‖ ^ 2 + η ^ 2 ≠ 0 from (by positivity : 0 < ‖q x‖ ^ 2 + η ^ 2).ne')

theorem norm_le_superlinearRegularizedNorm (η : ℝ) (q : V → F) (x : V) :
    ‖q x‖ ≤ superlinearRegularizedNorm η q x := by
  unfold superlinearRegularizedNorm
  exact (Real.sqrt_sq (norm_nonneg (q x))).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg η)))

theorem param_le_superlinearRegularizedNorm {η : ℝ} (hη : 0 ≤ η) (q : V → F) (x : V) :
    η ≤ superlinearRegularizedNorm η q x := by
  unfold superlinearRegularizedNorm
  exact (Real.sqrt_sq hη).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖q x‖)))

theorem superlinearRegularizedNorm_le_norm_add {η : ℝ} (hη : 0 ≤ η) (q : V → F) (x : V) :
    superlinearRegularizedNorm η q x ≤ ‖q x‖ + η := by
  unfold superlinearRegularizedNorm
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (norm_nonneg (q x)) hη]

/-- The derivative of the regularized norm, with the positive denominator cleared. -/
theorem superlinearRegularizedNorm_mul_fderiv {η : ℝ} (hη : 0 < η) {q : V → F}
    {x : V} (hq : DifferentiableAt ℝ q x) (v : V) :
    superlinearRegularizedNorm η q x * fderiv ℝ (superlinearRegularizedNorm η q) x v =
      ⟪q x, fderiv ℝ q x v⟫_ℝ := by
  have hz : 0 < ‖q x‖ ^ 2 + η ^ 2 := by positivity
  have h := ((hq.hasFDerivAt.norm_sq).add_const (η ^ 2)).sqrt hz.ne'
  unfold superlinearRegularizedNorm
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hz)]
  rw [two_nsmul, two_mul]

/-- The regularized Hilbert norm satisfies the differential inequality used for
the radial barrier, including the drift term. -/
theorem superlinearRegularizedNorm_mul_operator_ge {η : ℝ} (hη : 0 < η) {q : V → F}
    {x : V} (hq : ContDiffAt ℝ 2 q x) {a : ℝ} (ha : 0 ≤ a) (v : V) :
    ⟪q x, a • Δ q x + fderiv ℝ q x v⟫_ℝ ≤
      superlinearRegularizedNorm η q x *
        (a * Δ (superlinearRegularizedNorm η q) x +
          fderiv ℝ (superlinearRegularizedNorm η q) x v) := by
  let φ := superlinearRegularizedNorm η q
  let e := stdOrthonormalBasis ℝ V
  have hp : ContDiffAt ℝ 2 φ x := contDiffAt_superlinearRegularizedNorm hη hq
  have hp₀ : 0 < φ x := hη.trans_le (param_le_superlinearRegularizedNorm hη.le q x)
  have hd (w : V) :
      φ x * fderiv ℝ φ x w = ⟪q x, fderiv ℝ q x w⟫_ℝ :=
    superlinearRegularizedNorm_mul_fderiv hη (hq.differentiableAt (by norm_num)) w
  have hds (w : V) : ‖fderiv ℝ φ x w‖ ≤ ‖fderiv ℝ q x w‖ := by
    apply le_of_mul_le_mul_left _ hp₀
    have hc := abs_real_inner_le_norm (q x) (fderiv ℝ q x w)
    rw [← hd w, abs_mul, abs_of_pos hp₀, ← Real.norm_eq_abs] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right
      (norm_le_superlinearRegularizedNorm η q x) (norm_nonneg _))
  have hf : (fun y => ‖φ y‖ ^ 2) = fun y => ‖q y‖ ^ 2 + η ^ 2 := by
    funext y
    simp only [φ, superlinearRegularizedNorm, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by positivity)
  have hΔf : Δ (fun y => ‖φ y‖ ^ 2) x = Δ (fun y => ‖q y‖ ^ 2) x := by
    rw [hf]
    exact ((hq.norm_sq ℝ).laplacian_add (contDiffAt_const (c := η ^ 2))).trans (by simp)
  have he := hΔf
  rw [hp.laplacian_norm_sq e, hq.laplacian_norm_sq e, Real.inner_apply] at he
  have hS : (∑ i, ‖fderiv ℝ φ x (e i)‖ ^ 2) ≤ ∑ i, ‖fderiv ℝ q x (e i)‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hds _) _
  have hLap : ⟪q x, Δ q x⟫_ℝ ≤ φ x * Δ φ x := by linarith only [he, hS]
  rw [inner_add_right, real_inner_smul_right, mul_add, hd v]
  calc
    _ ≤ a * (φ x * Δ φ x) + ⟪q x, fderiv ℝ q x v⟫_ℝ :=
      add_le_add (mul_le_mul_of_nonneg_left hLap ha) le_rfl
    _ = _ := by ring

/-- The Kato inequality for a positive angular operator at one base point.
The forcing enters through its norm and regularization contributes η times the gap. -/
theorem superlinearRegularizedNorm_gap_inequality {η gap a : ℝ} (hη : 0 < η)
    (hgap : 0 ≤ gap) (ha : 0 ≤ a) {q : V → F} {x : V}
    (hq : ContDiffAt ℝ 2 q x) (v : V) (forcing angular : F)
    (hangle : gap * ‖q x‖ ^ 2 ≤ ⟪q x, angular⟫_ℝ)
    (heq : a • Δ q x + fderiv ℝ q x v = forcing + angular) :
    -‖forcing‖ - gap * η ≤
      a * Δ (superlinearRegularizedNorm η q) x +
        fderiv ℝ (superlinearRegularizedNorm η q) x v -
          gap * superlinearRegularizedNorm η q x := by
  let φ := superlinearRegularizedNorm η q
  have hηφ : η ≤ φ x := param_le_superlinearRegularizedNorm hη.le q x
  have hp : 0 < φ x := hη.trans_le hηφ
  have hϕ₂ : φ x ^ 2 = ‖q x‖ ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
  have hk := superlinearRegularizedNorm_mul_operator_ge hη hq ha v
  rw [heq, inner_add_right] at hk
  have hin := neg_le_of_abs_le (abs_real_inner_le_norm (q x) forcing)
  have hfac : φ x * (-‖forcing‖) ≤ ⟪q x, forcing⟫_ℝ := by
    calc
      _ ≤ ‖q x‖ * (-‖forcing‖) :=
        mul_le_mul_of_nonpos_right (norm_le_superlinearRegularizedNorm η q x) (neg_nonpos.mpr (norm_nonneg _))
      _ ≤ _ := by linarith only [hin]
  have hsmall : gap * η ^ 2 ≤ gap * η * φ x := by
    calc
      _ = (gap * η) * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hηφ (mul_nonneg hgap hη.le)
  apply le_of_mul_le_mul_left _ hp
  change φ x * (-‖forcing‖ - gap * η) ≤
    φ x * (a * Δ φ x + fderiv ℝ φ x v - gap * φ x)
  have hsq := congrArg (fun z : ℝ => gap * z) hϕ₂
  change ⟪q x, forcing⟫_ℝ + ⟪q x, angular⟫_ℝ ≤
    φ x * (a * Δ φ x + fderiv ℝ φ x v) at hk
  linarith only [hk, hfac, hangle, hsmall, hsq]

/-- Weak comparison for a nonnegative Laplacian coefficient, arbitrary drift,
and strictly positive zeroth-order gap on a compact base domain. -/
theorem superlinear_le_zero_on_compact {K : Set V} (hK : IsCompact K)
    {u a : V → ℝ} {v : V → V} {gap : ℝ} (hgap : 0 < gap)
    (hu : ContinuousOn u K) (hC : ∀ x ∈ interior K, ContDiffAt ℝ 2 u x)
    (ha : ∀ x ∈ interior K, 0 ≤ a x)
    (hineq : ∀ x ∈ interior K, gap * u x ≤ a x * Δ u x + fderiv ℝ u x (v x))
    (hbd : ∀ x ∈ frontier K, u x ≤ 0) :
    ∀ x ∈ K, u x ≤ 0 := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hu
  refine (hmax hx).trans ?_
  by_cases hI : y ∈ interior K
  · have hlocal : IsLocalMax u y := hmax.isLocalMaxOn.isLocalMax (mem_interior_iff_mem_nhds.mp hI)
    have hΔ := laplacian_nonpos_of_isLocalMax (hC y hI) hlocal
    have hi := hineq y hI
    rw [hlocal.fderiv_eq_zero, zero_apply, add_zero] at hi
    exact nonpos_of_mul_nonpos_right (hi.trans (mul_nonpos_of_nonneg_of_nonpos (ha y hI) hΔ)) hgap
  · exact hbd y ⟨subset_closure hy, hI⟩

end

end Schauder
