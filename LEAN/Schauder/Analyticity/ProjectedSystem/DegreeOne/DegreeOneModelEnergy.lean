import Schauder.Analyticity.ProjectedSystem.DegreeOne.DegreeOneRadialEnergyFubini
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RadialPowerDivergence

/-! # The degree-one model energy and its Euler operator -/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial Jacobi energy plus all axial derivatives of the height
`r B` equals the full degree-one Dirichlet energy of `B`. -/
theorem degreeOne_model_energy (hk : 1 ≤ k) (B : Point n → E)
    (hB : ContDiff ℝ 1 B) (hc : HasCompactSupport B) (hs : ∀ p ∈ tsupport B, 0 < p.1)
    (Ω : Set (Vec n)) :
    (∫ p in Ioi (0 : ℝ) ×ˢ Ω, p.1^(k-1) *
      (‖B p + p.1 • dirDeriv (radialDir n) B p‖^2 + ((k : ℝ)-1)*‖B p‖^2 +
        ∑ i : Fin n, ‖p.1 • dirDeriv (tangentDir i) B p‖^2)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ω, p.1^(k+1) *
        (∑ j : Fin (n+1), ‖dirDeriv (coordDir n j) B p‖^2) := by
  let L (p : Point n) := p.1^(k-1) * (‖B p + p.1 • dirDeriv (radialDir n) B p‖^2 +
    ((k : ℝ)-1)*‖B p‖^2)
  let R (p : Point n) := p.1^(k+1) * ‖dirDeriv (radialDir n) B p‖^2
  let Y (p : Point n) := p.1^(k+1) * ∑ i : Fin n, ‖dirDeriv (tangentDir i) B p‖^2
  have hd (u : Point n) : Continuous (dirDeriv u B) :=
    (hB.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hL : Continuous L := (continuous_fst.pow _).mul
    (((hB.continuous.add (continuous_fst.smul (hd (radialDir n)))).norm.pow 2).add
      ((continuous_const (y := (k : ℝ)-1)).mul (hB.continuous.norm.pow 2)))
  have hR : Continuous R := (continuous_fst.pow _).mul ((hd (radialDir n)).norm.pow 2)
  have hY : Continuous Y := (continuous_fst.pow _).mul
    (continuous_finsetSum _ fun i _ => (hd (tangentDir i)).norm.pow _)
  have hcD (p : Point n) (hp : p ∉ tsupport B) (u : Point n) : dirDeriv u B p = 0 := by
    simp only [dirDeriv,fderiv_of_notMem_tsupport ℝ hp,zero_apply]
  have compact_of_zero {f : Point n → ℝ} (hf : ∀ p ∉ tsupport B, f p = 0) : HasCompactSupport f :=
    hc.mono' fun p hp => by_contra fun hn => hp (hf p hn)
  have hiL := hL.integrable_of_hasCompactSupport (μ := volume)
    (compact_of_zero (by intro p hp; simp [L,hcD p hp,image_eq_zero_of_notMem_tsupport hp]))
  have hiR := hR.integrable_of_hasCompactSupport (μ := volume)
    (compact_of_zero (by intro p hp; simp [R,hcD p hp]))
  have hiY := hY.integrable_of_hasCompactSupport (μ := volume)
    (compact_of_zero (by intro p hp; simp [Y,hcD p hp]))
  have hpow (r : ℝ) : r^(k-1) * r^2 = r^(k+1) := by
    rw [← pow_add,show k-1+2=k+1 by omega]
  have hleft (p : Point n) : p.1^(k-1) *
      (‖B p + p.1 • dirDeriv (radialDir n) B p‖^2 + ((k : ℝ)-1)*‖B p‖^2 +
        ∑ i : Fin n, ‖p.1 • dirDeriv (tangentDir i) B p‖^2) = L p + Y p := by
    simp only [L,Y,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum,mul_add,
      ← mul_assoc,hpow]
  have hr (p : Point n) : p.1^(k+1) * (∑ j : Fin (n+1), ‖dirDeriv (coordDir n j) B p‖^2) =
      R p + Y p := by rw [Fin.sum_univ_succ,mul_add]; rfl
  simp only [hleft,hr,integral_add hiL.restrict hiY.restrict,integral_add hiR.restrict hiY.restrict]
  exact congrArg (· + ∫ p in Ioi (0 : ℝ) ×ˢ Ω, Y p) (degreeOne_radial_axial_energy_cancellation hk B hB hc hs Ω)

/-- Expanding the scaled degree-one Euler expression of the quadratic
energy yields the manuscript's `r² L₁`, including the radial drift. -/
theorem scaled_degreeOne_gradient_divergence (k : ℕ) (B : Point n → E)
    (hB : ContDiff ℝ 2 B) {p : Point n} (hp : p.1 ≠ 0) :
    (k : ℝ) • (p.1 • dirDeriv (radialDir n) B p) +
      p.1 • (∑ j, dirDeriv (coordDir n j) (fun q => q.1 • dirDeriv (coordDir n j) B q) p) =
      p.1^2 • degreeOneOp k B p := by
  have hd (j : Fin (n+1)) : ContDiff ℝ 1 (dirDeriv (coordDir n j) B) :=
    (hB.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hcol (j : Fin (n+1)) :
      dirDeriv (coordDir n j) (fun q => q.1 • dirDeriv (coordDir n j) B q) p =
        p.1 • dirDeriv (coordDir n j) (dirDeriv (coordDir n j) B) p +
          (coordDir n j).1 • dirDeriv (coordDir n j) B p := by
    exact congrArg (fun L : Point n →L[ℝ] E => L (coordDir n j))
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul
        (((hd j).differentiable one_ne_zero p).hasFDerivAt)).fderiv)
  simp only [hcol,Finset.sum_add_distrib,← Finset.smul_sum]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun j : Fin (n+1) =>
    (coordDir n j).1 • dirDeriv (coordDir n j) B p)]
  simp only [coordDir, Fin.cases_zero, Fin.cases_succ, tangentDir, radialDir,one_smul,
    zero_smul,Finset.sum_const_zero,add_zero,degreeOneOp,smul_add,smul_smul]
  rw [show p.1^2 * (((k : ℝ)+1)/p.1) = (k : ℝ)*p.1+p.1 by field_simp,
    pow_two,add_smul]
  abel

/-- Bilinear Green identity for the degree-one energy. The test may be
any compactly supported coefficient field in the positive cylinder. -/
theorem degreeOne_energy_green (k : ℕ) (B C : Point n → E)
    (hB : ContDiff ℝ 2 B) (hC : ContDiff ℝ 1 C) (hc : HasCompactSupport C)
    (Ω : Set (Point n)) (hs : tsupport C ⊆ Ω) (hr : ∀ p ∈ Ω, 0 < p.1) :
    (∫ p in Ω, p.1^(k+1) * ∑ j,
      ⟪dirDeriv (coordDir n j) B p,dirDeriv (coordDir n j) C p⟫_ℝ) =
      -(∫ p in Ω, p.1^(k+1) * ⟪degreeOneOp k B p,C p⟫_ℝ) := by
  let : (volume : Measure (Point n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  let F (j : Fin (n+1)) (p : Point n) := p.1^(k+1) • dirDeriv (coordDir n j) B p
  have hB' (j : Fin (n+1)) : ContDiff ℝ 1 (dirDeriv (coordDir n j) B) :=
    (hB.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hF (j) : ContDiff ℝ 1 (F j) := (contDiff_fst.pow _).smul (hB' j)
  let L (j : Fin (n+1)) (p : Point n) := ⟪F j p,dirDeriv (coordDir n j) C p⟫_ℝ
  let R (j : Fin (n+1)) (p : Point n) := ⟪dirDeriv (coordDir n j) (F j) p,C p⟫_ℝ
  have hLz (j p) (hp : p ∉ tsupport C) : L j p = 0 := by
    simp only [L,dirDeriv,fderiv_of_notMem_tsupport ℝ hp,zero_apply,inner_zero_right]
  have hRz (j p) (hp : p ∉ tsupport C) : R j p = 0 := by
    simp only [R,image_eq_zero_of_notMem_tsupport hp,inner_zero_right]
  have hi {f : Point n → ℝ} (hf : Continuous f) (hz : ∀ p ∉ tsupport C, f p = 0) :
      IntegrableOn f Ω volume :=
    (hf.integrable_of_hasCompactSupport (hc.mono' fun p hp => by_contra fun h => hp (hz p h))).restrict
  have hiL (j) : IntegrableOn (L j) Ω volume :=
    hi ((hF j).continuous.inner ((hC.continuous_fderiv one_ne_zero).clm_apply continuous_const)) (hLz j)
  have hiR (j) : IntegrableOn (R j) Ω volume :=
    hi ((((hF j).continuous_fderiv one_ne_zero).clm_apply continuous_const).inner hC.continuous) (hRz j)
  have hIBP (j) : (∫ p in Ω, L j p) = -(∫ p in Ω, R j p) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => hLz j p (fun h => hp (hs h))),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => hRz j p (fun h => hp (hs h)))]
    exact TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
      (E := Point n) (μ := volume) (f := F j) (innerSL ℝ) (fun p _ => (hF j).contDiffAt) hC hc (coordDir n j)
  have hcol (p : Point n) (j : Fin (n+1)) :
      dirDeriv (coordDir n j) (F j) p =
        p.1^(k+1) • dirDeriv (coordDir n j) (dirDeriv (coordDir n j) B) p +
        ((((k : ℝ)+1)*p.1^k)*(coordDir n j).1) • dirDeriv (coordDir n j) B p := by
    have h := congrArg (fun T : Point n →L[ℝ] E => T (coordDir n j))
      ((((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow (k+1)).smul
        (((hB' j).differentiable one_ne_zero p).hasFDerivAt)).fderiv)
    simpa only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,Nat.add_sub_cancel,
      nsmul_eq_mul,smul_eq_mul,Nat.cast_add,Nat.cast_one, mul_assoc,ContinuousLinearMap.coe_fst',
      Function.comp_apply, F, dirDeriv, Pi.smul_def] using! h
  have hsum (p : Point n) (hp : p ∈ Ω) :
      ∑ j, dirDeriv (coordDir n j) (F j) p = p.1^(k+1) • degreeOneOp k B p := by
    simp only [hcol,Finset.sum_add_distrib,← Finset.smul_sum]
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun j : Fin (n+1) =>
      ((((k : ℝ)+1)*p.1^k)*(coordDir n j).1) • dirDeriv (coordDir n j) B p)]
    simp only [degreeOneOp,coordDir,Fin.cases_zero,Fin.cases_succ,radialDir,tangentDir,
      mul_one,mul_zero,zero_smul,Finset.sum_const_zero,add_zero,smul_add,smul_smul]
    rw [show p.1^(k+1) * (((k : ℝ)+1)/p.1) = ((k : ℝ)+1)*p.1^k by
      rw [pow_succ]; field_simp [(hr p hp).ne']]
    abel
  have hright (p : Point n) : (∑ j, R j p) = p.1^(k+1) * ⟪degreeOneOp k B p,C p⟫_ℝ := by
    by_cases hp : p ∈ Ω
    · simp only [R,← sum_inner,hsum p hp,real_inner_smul_left]
    · simp only [hRz _ p (fun h => hp (hs h)),Finset.sum_const_zero,
        image_eq_zero_of_notMem_tsupport (fun h => hp (hs h)),inner_zero_right,mul_zero]
  have hleft (p : Point n) : (∑ j, L j p) =
      p.1^(k+1) * ∑ j, ⟪dirDeriv (coordDir n j) B p,dirDeriv (coordDir n j) C p⟫_ℝ := by
    simp only [L,F,real_inner_smul_left,Finset.mul_sum]
  simp_rw [← hleft,← hright]
  rw [integral_finsetSum _ (fun j _ => hiL j),integral_finsetSum _ (fun j _ => hiR j)]
  simp only [hIBP,Finset.sum_neg_distrib]

end Schauder.Analyticity
