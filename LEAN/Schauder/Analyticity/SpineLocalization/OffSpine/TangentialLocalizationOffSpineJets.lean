import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineJetRescale

/-!
# Transport of the off-spine spectral jet estimates

After multiplication by the square of the scale ratio, every original
weighted jet is a bounded scalar multiple of its rescaled spectral term.
-/

namespace Schauder.Analyticity

open Metric
open scoped ContDiff NNReal RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The scale factors linking the original weighted jets to the rescaled
spectral outputs. The second derivative uses the relative radial coordinate
squared. In the mixed angular derivative the square root of the rescaled
spectrum supplies one power of the scale ratio. -/
def superlinearOffSpineJetFactor (term : SuperlinearResolventTerm V) (ratio relative : ℝ) : ℝ :=
  match term with
  | .value => ratio ^ 2
  | .deriv _ => ratio * relative
  | .angular => 1
  | .second _ _ => relative ^ 2
  | .angularDeriv _ => relative

/-- Reweighting the original jet by `(ρ / r₀)²` makes every term
comparable to its output from the normalized spectral interior estimate. -/
theorem superlinearWeightedSpectralTerm_offSpine_rescale [FiniteDimensional ℝ V]
    (term : SuperlinearResolventTerm V) (eigen : ℕ → ℝ) {e p x : V} {ρ : ℝ}
    {q : V → CountableAngularModes} (hρ : 0 < ρ) (hr₀ : 0 < superlinearRadius e p)
    (hq : ContDiffAt ℝ 2 q (p + ρ • x)) (i : ℕ) :
    let y := p + ρ • x
    let r₀ := superlinearRadius e p
    let ratio := ρ / r₀
    let relative := superlinearRadius e y / r₀
    let u := fun z => q (p + ρ • z)
    ((ratio ^ 2 : ℝ) : ℂ) * superlinearWeightedSpectralTerm term eigen e q y i =
      (superlinearOffSpineJetFactor term ratio relative : ℂ) *
        superlinearSpectralTerm term (fun j => ratio ^ 2 * eigen j) u x i := by
  intro y r₀ ratio relative u
  have hTerm :
      superlinearWeightedSpectralTerm term eigen e q y i =
        ((((superlinearRadius e y / ρ) ^ term.baseOrder : ℝ)) : ℂ) *
          superlinearSpectralTerm term eigen u x i :=
    superlinearWeightedSpectralTerm_rescale term eigen (e := e) hρ.ne' hq i
  have hRatio : ratio * (superlinearRadius e y / ρ) = relative := by
    change (ρ / r₀) * (superlinearRadius e y / ρ) = superlinearRadius e y / r₀
    have hr : r₀ ≠ 0 := hr₀.ne'
    field_simp [hρ.ne', hr]
  have hRatioC : (ratio : ℂ) * ((superlinearRadius e y / ρ : ℝ) : ℂ) =
      (relative : ℂ) := by
    rw [← Complex.ofReal_mul, hRatio]
  have hRatio₀ : 0 ≤ ratio := div_nonneg hρ.le hr₀.le
  have hSqrt : √(ratio ^ 2 * eigen i) = ratio * √(eigen i) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hRatio₀]
  rw [hTerm]
  cases term <;>
    simp only [superlinearOffSpineJetFactor, superlinearSpectralTerm,
      SuperlinearResolventTerm.baseOrder, pow_zero, pow_one, Complex.ofReal_one, one_mul,
      Complex.ofReal_pow, Complex.ofReal_mul, hSqrt, ← hRatioC] <;> ring

private theorem offSpine_relativeRadius_holderBoundOn {e : V} (he : ‖e‖ = 1)
    {α : ℝ≥0} (hα : α ≤ 1) {ratio : ℝ} (hRatio : 0 ≤ ratio) (hRatio₁ : ratio ≤ 1) :
    HolderBoundOn α (ball (0 : V) (1 / 8))
      (fun x => 1 + superlinearRadius e (ratio • x)) 2 := by
  refine ⟨fun x hx => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  · have hNorm : ‖ratio • x‖ < (1 / 8 : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg hRatio]
      exact (mul_le_of_le_one_left (norm_nonneg x) hRatio₁).trans_lt (mem_ball_zero_iff.mp hx)
    have hAbs : |superlinearRadius e (ratio • x)| ≤ ‖ratio • x‖ := by
      simpa only [superlinearRadius, he, one_mul] using abs_real_inner_le_norm e (ratio • x)
    rw [Real.norm_eq_abs, NNReal.coe_ofNat]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hAbs, hNorm])
  · have hDist : dist (1 + superlinearRadius e (ratio • x))
        (1 + superlinearRadius e (ratio • y)) ≤ dist x y := by
      rw [Real.dist_eq]
      simp only [superlinearRadius, add_sub_add_left_eq_sub, ← inner_sub_right, ← smul_sub]
      calc
        _ ≤ ‖e‖ * ‖ratio • (x - y)‖ := abs_real_inner_le_norm e (ratio • (x - y))
        _ ≤ _ := by
          rw [he, one_mul, norm_smul, Real.norm_of_nonneg hRatio, dist_eq_norm]
          exact mul_le_of_le_one_left (norm_nonneg _) hRatio₁
    have hxy : dist x y ≤ 1 := by
      have hx' : dist x (0 : V) < (1 / 8 : ℝ) := hx
      have hy' : dist y (0 : V) < (1 / 8 : ℝ) := hy
      linarith only [dist_triangle_right x y (0 : V), hx', hy']
    have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα
    have hPow := Real.rpow_le_rpow_of_exponent_ge' (dist_nonneg (x := x) (y := y))
      hxy α.coe_nonneg hα'
    rw [Real.rpow_one] at hPow
    exact hDist.trans (hPow.trans
      (le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg _) (by norm_num)))

/-- The scalar factors in the off-spine jet transport have a common
Hölder bound on the fixed rescaled ball. -/
theorem superlinearOffSpineJetFactor_holderBoundOn (term : SuperlinearResolventTerm V)
    {e : V} (he : ‖e‖ = 1) {α : ℝ≥0} (hα : α ≤ 1)
    {ratio : ℝ} (hRatio : 0 ≤ ratio) (hRatio₁ : ratio ≤ 1) :
    HolderBoundOn α (ball (0 : V) (1 / 8))
      (fun x => superlinearOffSpineJetFactor term ratio
        (1 + superlinearRadius e (ratio • x))) 8 := by
  have hR := offSpine_relativeRadius_holderBoundOn he hα hRatio hRatio₁
  have hConst (c : ℝ) (hc : 0 ≤ c) (hc₁ : c ≤ 8) :
      HolderBoundOn α (ball (0 : V) (1 / 8)) (fun _ => c) 8 := by
    refine ⟨fun _ _ => ?_, HolderOnWith.of_dist_le fun _ _ _ _ => ?_⟩
    · simpa only [Real.norm_of_nonneg hc, NNReal.coe_ofNat] using hc₁
    · rw [dist_self]
      positivity
  cases term with
  | value =>
    exact hConst (ratio ^ 2) (sq_nonneg _) ((pow_le_pow_left₀ hRatio hRatio₁ 2).trans (by norm_num))
  | deriv _ =>
    have hNN : ‖ratio‖₊ ≤ (1 : ℝ≥0) := by
      exact_mod_cast (show ‖ratio‖ ≤ 1 from (Real.norm_of_nonneg hRatio).trans_le hRatio₁)
    have hB : ‖ratio‖₊ * (2 : ℝ≥0) ≤ 8 :=
      (mul_le_mul_of_nonneg_right hNN zero_le).trans (by norm_num)
    simpa only [superlinearOffSpineJetFactor, smul_eq_mul] using (hR.const_smul ratio).mono hB
  | angular => exact hConst 1 (by norm_num) (by norm_num)
  | second _ _ =>
    have hB : (2 : ℝ≥0) * 2 * 2 = 8 := by norm_num
    simpa only [superlinearOffSpineJetFactor, pow_two, smul_eq_mul, hB] using hR.smul hR
  | angularDeriv _ => exact hR.mono (by norm_num)

end Schauder.Analyticity
