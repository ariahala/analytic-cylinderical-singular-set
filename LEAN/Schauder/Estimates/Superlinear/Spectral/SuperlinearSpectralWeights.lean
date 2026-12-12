import Schauder.Estimates.Superlinear.Spectral.SuperlinearSpectralInterior
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-! Weighted graph comparisons for the positive angular spectrum. -/

namespace Schauder

open scoped ENNReal NNReal InnerProductSpace

noncomputable section

/-- Construct a bounded diagonal operator on the spectral Hilbert space from
a uniform scalar bound. -/
private def boundedAngularDiagonal (c : ℕ → ℝ) {M : ℝ} (h : ∀ i, |c i| ≤ M) :
    CountableAngularModes →L[ℂ] CountableAngularModes :=
  lp.diagonalCLM (p := 2) ⟨fun i => (c i : ℂ), memℓp_infty ⟨M, by
    rintro _ ⟨i, rfl⟩
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h i⟩⟩

@[simp]
private theorem boundedAngularDiagonal_apply (c : ℕ → ℝ) {M : ℝ} (h : ∀ i, |c i| ≤ M)
    (x : CountableAngularModes) (i : ℕ) :
    boundedAngularDiagonal c h x i = (c i : ℂ) * x i := lp.diagonalCLM_apply _ _ _

private theorem norm_boundedAngularDiagonal_le (c : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, |c i| ≤ M) : ‖boundedAngularDiagonal c h‖ ≤ M := by
  unfold boundedAngularDiagonal
  rw [lp.norm_diagonalCLM]
  exact lp.norm_le_of_forall_le hM fun i => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h i

private theorem abs_inv_eigen_le {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) (i : ℕ) :
    |(eigen i)⁻¹| ≤ gap⁻¹ := by
  rw [abs_of_nonneg (inv_nonneg.mpr (hgap.le.trans (heigen i)))]
  exact inv_anti₀ hgap (heigen i)

private theorem abs_inv_sqrt_eigen_le {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) (i : ℕ) :
    |(Real.sqrt (eigen i))⁻¹| ≤ (Real.sqrt gap)⁻¹ := by
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_anti₀ (Real.sqrt_pos.2 hgap) (Real.sqrt_le_sqrt (heigen i))

/-- Invert the positive angular operator, as a bounded map on normalized
spectral coefficients. -/
def superlinearAngularInverse {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) : CountableAngularModes →L[ℂ] CountableAngularModes :=
  boundedAngularDiagonal (fun i => (eigen i)⁻¹) (abs_inv_eigen_le hgap eigen heigen)

@[simp]
theorem superlinearAngularInverse_apply {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) (x : CountableAngularModes) (i : ℕ) :
    superlinearAngularInverse hgap eigen heigen x i = (eigen i : ℂ)⁻¹ * x i := by
  rw [superlinearAngularInverse, boundedAngularDiagonal_apply, Complex.ofReal_inv]

theorem norm_superlinearAngularInverse_le {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) :
    ‖superlinearAngularInverse hgap eigen heigen‖ ≤ gap⁻¹ :=
  norm_boundedAngularDiagonal_le _ (inv_nonneg.mpr hgap.le) _

/-- Invert the positive square root of the angular operator. -/
def superlinearAngularInverseSqrt {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) : CountableAngularModes →L[ℂ] CountableAngularModes :=
  boundedAngularDiagonal (fun i => (Real.sqrt (eigen i))⁻¹)
    (abs_inv_sqrt_eigen_le hgap eigen heigen)

@[simp]
theorem superlinearAngularInverseSqrt_apply {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) (x : CountableAngularModes) (i : ℕ) :
    superlinearAngularInverseSqrt hgap eigen heigen x i =
      (Real.sqrt (eigen i) : ℂ)⁻¹ * x i := by
  rw [superlinearAngularInverseSqrt, boundedAngularDiagonal_apply, Complex.ofReal_inv]

theorem norm_superlinearAngularInverseSqrt_le {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) :
    ‖superlinearAngularInverseSqrt hgap eigen heigen‖ ≤ (Real.sqrt gap)⁻¹ :=
  norm_boundedAngularDiagonal_le _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) _

/-- The graph of the positive diagonal operator has the indicated unique inverse value. -/
theorem superlinearAngularInverse_eq_iff {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) {u v : CountableAngularModes} :
    superlinearAngularInverse hgap eigen heigen v = u ↔
      ∀ i, v i = (eigen i : ℂ) * u i := by
  have hn (i : ℕ) : (eigen i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    ((hgap.trans_le (heigen i)).ne')
  constructor
  · intro h i
    change v i = (eigen i : ℂ) * u i
    rw [← h, superlinearAngularInverse_apply, ← mul_assoc, mul_inv_cancel₀ (hn i), one_mul]
  · intro h
    ext i
    rw [superlinearAngularInverse_apply, h i, ← mul_assoc, inv_mul_cancel₀ (hn i), one_mul]

local instance : InnerProductSpace ℝ CountableAngularModes :=
  InnerProductSpace.complexToReal

/-- A positive lower spectral bound gives the real Hilbert energy inequality
for every element and its angular image in the graph. -/
theorem gap_mul_norm_sq_le_angular_inner {gap : ℝ} {eigen : ℕ → ℝ}
    (heigen : ∀ i, gap ≤ eigen i) {u Au : CountableAngularModes}
    (hAu : ∀ i, Au i = (eigen i : ℂ) * u i) :
    gap * ‖u‖ ^ 2 ≤ ⟪u, Au⟫_ℝ := by
  change gap * ‖u‖ ^ 2 ≤ (⟪u, Au⟫_ℂ : ℂ).re
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm : ‖u‖ ^ 2 = ∑' i, ‖u i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp u
  have hs : Summable (fun i => ‖u i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp u).summable hp
  have hi (i : ℕ) : (⟪u i, Au i⟫_ℂ : ℂ).re = eigen i * ‖u i‖ ^ 2 := by
    have h : (⟪u i, u i⟫_ℂ : ℂ).re = ‖u i‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) (u i)).symm
    rw [hAu, ← smul_eq_mul, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, h]
  have hinner := lp.summable_inner (𝕜 := ℂ) u Au
  rw [hnorm, ← tsum_mul_left, lp.inner_eq_tsum, Complex.re_tsum hinner]
  exact (hs.mul_left gap).tsum_le_tsum
    (fun i => (mul_le_mul_of_nonneg_right (heigen i) (sq_nonneg ‖u i‖)).trans_eq (hi i).symm)
    (Complex.reCLM.summable hinner)

/-- On the high block, (1+μ=λ+c), where (c=k) for the shifted Jacobi
operator. The graph multiplier and the spectral weight for two additional
Sobolev derivatives are comparable uniformly in the mode. -/
theorem superlinear_spectral_weight_comparison {gap c ell : ℝ}
    (hgap : 0 < gap) (hc : 0 ≤ c) (hell : gap ≤ ell) :
    ell ≤ ell + c ∧ ell + c ≤ (1 + c / gap) * ell ∧
      √ell ≤ √(ell + c) ∧ √(ell + c) ≤ √(1 + c / gap) * √ell := by
  have hell0 : 0 ≤ ell := hgap.le.trans hell
  have hlo : ell ≤ ell + c := le_add_of_nonneg_right hc
  have hhi : ell + c ≤ (1 + c / gap) * ell := by
    have h := mul_le_mul_of_nonneg_left hell (div_nonneg hc hgap.le)
    have heq : (c / gap) * gap = c := by field_simp
    rw [heq] at h
    linarith only [h]
  refine ⟨hlo, hhi, Real.sqrt_le_sqrt hlo, ?_⟩
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hhi

end

end Schauder
