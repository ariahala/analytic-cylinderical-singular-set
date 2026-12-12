import Schauder.Analyticity.ProjectedSystem.AreaVariation.StationaryRegularArea
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Radial cutoff first variation of a stationary varifold -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

variable {D : ℕ}

/-- The projection traced in the first variation has trace equal to the
dimension of its regular support chart. -/
theorem tangentProjection_trace_eq_of_mem_regularSet {S : Set (Vec D)} {N : ℕ}
    {x : Vec D} (hx : x ∈ regularSet N S) :
    LinearMap.trace ℝ (Vec D) (tangentProjection S x).toLinearMap = (N : ℝ) := by
  obtain ⟨hxS, e, htarget, hsm, hrank⟩ := hx
  let q := e.symm ⟨x, hxS⟩
  have hq : q ∈ e.source := e.map_target htarget
  have he : (e q).val = x := congrArg Subtype.val (e.right_inv htarget)
  let L := fderiv ℝ (fun p => (e p).val) q
  have hP : tangentProjection S x = L.range.starProjection := by
    rw [← he]
    exact tangentProjection_eq_chartFDeriv_starProjection e hq
      ((hsm 1).contDiffAt (e.open_source.mem_nhds hq)) (hrank q hq)
  rw [hP]
  have hproj : LinearMap.IsProj L.range L.range.starProjection.toLinearMap :=
    ⟨L.range.starProjection_apply_mem, fun z hz => L.range.starProjection_eq_self_iff.mpr hz⟩
  rw [hproj.trace, LinearMap.finrank_range_of_inj (f := L.toLinearMap) (hrank q hq)]
  simp [Vec]

/-- The radial energy perpendicular to the support tangent projection is
nonnegative. -/
theorem tangentProjection_radial_energy_nonneg (S : Set (Vec D)) (x e : Vec D) :
    0 ≤ ‖e‖ ^ 2 - ⟪e, tangentProjection S x e⟫ := by
  let T := Submodule.span ℝ (tangentConeAt ℝ S x)
  apply sub_nonneg.mpr
  calc
    ⟪e, tangentProjection S x e⟫ ≤ ‖e‖ * ‖T.starProjection e‖ := real_inner_le_norm _ _
    _ ≤ ‖e‖ * ‖e‖ := mul_le_mul_of_nonneg_left (T.norm_starProjection_apply_le e) (norm_nonneg _)
    _ = ‖e‖ ^ 2 := (pow_two _).symm

private theorem trace_fderiv_radialCutoff (c x : Vec D) (P : PlaneMatrix D)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    LinearMap.trace ℝ (Vec D)
        (((fderiv ℝ (fun y : Vec D => φ (‖y - c‖ ^ 2) • (y - c)) x).comp P).toLinearMap) =
      φ (‖x - c‖ ^ 2) * LinearMap.trace ℝ (Vec D) P.toLinearMap +
        2 * deriv φ (‖x - c‖ ^ 2) * ⟪x-c, P (x-c)⟫ := by
  let e (y : Vec D) := y - c
  let L : Vec D →L[ℝ] ℝ := innerSL ℝ (e x)
  have he : HasFDerivAt e (ContinuousLinearMap.id ℝ (Vec D)) x :=
    (hasFDerivAt_id x).sub_const c
  have hnorm := he.norm_sq
  have hφ' : HasDerivAt φ (deriv φ (‖e x‖ ^ 2)) (‖e x‖ ^ 2) :=
    (hφ.differentiable (by simp) _).hasDerivAt
  have hfield := (hφ'.comp_hasFDerivAt x hnorm).smul he
  change LinearMap.trace ℝ (Vec D)
      (((fderiv ℝ ((φ ∘ fun y => ‖e y‖ ^ 2) • e) x).comp P).toLinearMap) = _
  rw [hfield.fderiv]
  simp only [Function.comp_apply]
  have hsplit : ((φ (‖e x‖ ^ 2) • P).toLinearMap +
      ((2 * deriv φ (‖e x‖ ^ 2)) • (L.comp P).toLinearMap).smulRight (e x)) =
      (((φ (‖e x‖ ^ 2) • ContinuousLinearMap.id ℝ (Vec D) +
        (deriv φ (‖e x‖ ^ 2) • (2 • (innerSL ℝ (e x)).comp
          (ContinuousLinearMap.id ℝ (Vec D)))).smulRight (e x)).comp P).toLinearMap) := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, L]
    rw [mul_comm (2 : ℝ) (deriv φ (‖e x‖ ^ 2)), mul_assoc]
  rw [← hsplit, map_add, LinearMap.trace_smulRight]
  change LinearMap.trace ℝ (Vec D) (φ (‖e x‖ ^ 2) • P.toLinearMap) +
    (2 * deriv φ (‖e x‖ ^ 2)) * (L.comp P) (e x) = _
  rw [map_smul]
  rfl

private theorem hasCompactSupport_radialCutoff (c : Vec D) {R : ℝ} (hR : 0 ≤ R) {φ : ℝ → ℝ}
    (hzero : ∀ t, R ^ 2 ≤ t → φ t = 0) :
    HasCompactSupport (fun x : Vec D => φ (‖x - c‖ ^ 2) • (x - c)) := by
  refine (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal ?_ isClosed_closedBall
  intro x hx
  by_contra h
  have hdist : R < ‖x - c‖ := by simpa only [mem_closedBall, dist_eq_norm, not_le] using h
  have hz : φ (‖x - c‖ ^ 2) = 0 := hzero _ (pow_le_pow_left₀ hR hdist.le _)
  exact hx (show φ (‖x - c‖ ^ 2) • (x - c) = 0 by simp [hz])

private theorem contDiff_radialCutoff (c : Vec D) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (fun x : Vec D => φ (‖x - c‖ ^ 2) • (x - c)) := by
  have hlin : ContDiff ℝ 1 (fun x : Vec D => x - c) := contDiff_id.sub contDiff_const
  exact (hφ.comp (ContDiff.norm_sq (𝕜 := ℝ) hlin)).smul hlin

/-- Testing stationarity with a smooth cutoff of squared distance times the
radial vector gives the radial first-variation identity, including
integrability of the scalar integrand. -/
theorem Stationary.radial_cutoff_firstVariation {M : VarifoldMeasure D} (hM : Stationary M)
    (c : Vec D) {R : ℝ} (hR : 0 ≤ R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hzero : ∀ t, R ^ 2 ≤ t → φ t = 0) :
    let f (z : Vec D × PlaneMatrix D) :=
      φ (‖z.1 - c‖ ^ 2) * LinearMap.trace ℝ (Vec D) z.2.toLinearMap +
        2 * deriv φ (‖z.1 - c‖ ^ 2) * ⟪z.1-c, z.2 (z.1-c)⟫
    Integrable f M ∧ (∫ z, f z ∂M) = 0 := by
  intro f
  let X (x : Vec D) := φ (‖x - c‖ ^ 2) • (x - c)
  have hformula (z : Vec D × PlaneMatrix D) :
      LinearMap.trace ℝ (Vec D) (((fderiv ℝ X z.1).comp z.2).toLinearMap) = f z :=
    trace_fderiv_radialCutoff c z.1 z.2 hφ
  rw [← show (fun z => LinearMap.trace ℝ (Vec D) (((fderiv ℝ X z.1).comp z.2).toLinearMap)) = f from
    funext hformula]
  exact hM X (contDiff_radialCutoff c hφ) (hasCompactSupport_radialCutoff c hR hzero)

/-- The radial first variation for the spatial marginal of a multiplicity-one
stationary surface, with the dimension of its regular tangent planes explicit. -/
theorem IsMultiplicityOneStationary.radial_cutoff_firstVariation_weight {N : ℕ}
    {M : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M)
    (c : Vec D) {R : ℝ} (hR : 0 ≤ R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hzero : ∀ t, R ^ 2 ≤ t → φ t = 0) :
    let f (x : Vec D) := (N : ℝ) * φ (‖x - c‖ ^ 2) +
      2 * deriv φ (‖x - c‖ ^ 2) * ⟪x-c, tangentProjection (weight M).support x (x-c)⟫
    Integrable f (weight M) ∧ (∫ x, f x ∂(weight M)) = 0 := by
  intro f
  let S := (weight M).support
  let X (x : Vec D) := φ (‖x - c‖ ^ 2) • (x - c)
  let g (x : Vec D) := LinearMap.trace ℝ (Vec D)
    (((fderiv ℝ X x).comp (tangentProjection S x)).toLinearMap)
  have h := hM.firstVariation_regularArea X (contDiff_radialCutoff c hφ) (hasCompactSupport_radialCutoff c hR hzero)
  have hEq : g =ᵐ[(hausdorffArea N).restrict (regularSet N S)] f := by
    filter_upwards [ae_restrict_mem (μ := hausdorffArea N)
      (measurableSet_regularSet N (weight M).isClosed_support.measurableSet)] with x hx
    change LinearMap.trace ℝ (Vec D) (((fderiv ℝ X x).comp (tangentProjection S x)).toLinearMap) = _
    change LinearMap.trace ℝ (Vec D)
      (((fderiv ℝ (fun y : Vec D => φ (‖y - c‖ ^ 2) • (y - c)) x).comp (tangentProjection S x)).toLinearMap) = _
    rw [trace_fderiv_radialCutoff c x (tangentProjection S x) hφ, tangentProjection_trace_eq_of_mem_regularSet hx]
    dsimp only [f, S]
    rw [mul_comm (φ (‖x-c‖ ^ 2)) (N : ℝ)]
  rw [hM.weight_eq_regularArea]
  exact ⟨h.1.congr hEq, (integral_congr_ae hEq.symm).trans h.2⟩

/-- The spatial integral that occurs in differentiating the rescaled radial
mass is nonnegative for a decreasing cutoff. Stationarity eliminates the
dimension term, leaving the perpendicular radial energy. -/
theorem IsMultiplicityOneStationary.radial_cutoff_scaling_integral_nonneg {N : ℕ}
    {M : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M)
    (c : Vec D) {R : ℝ} (hR : 0 ≤ R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hzero : ∀ t, R ^ 2 ≤ t → φ t = 0) (hdec : ∀ t, 0 ≤ t → deriv φ t ≤ 0) :
    0 ≤ ∫ x, (-(N : ℝ)) * φ (‖x - c‖ ^ 2) - 2 * deriv φ (‖x - c‖ ^ 2) * ‖x - c‖ ^ 2 ∂(weight M) := by
  let g (x : Vec D) := (-(N : ℝ)) * φ (‖x - c‖ ^ 2) - 2 * deriv φ (‖x - c‖ ^ 2) * ‖x - c‖ ^ 2
  let f (x : Vec D) := (N : ℝ) * φ (‖x - c‖ ^ 2) +
    2 * deriv φ (‖x - c‖ ^ 2) * ⟪x-c, tangentProjection (weight M).support x (x-c)⟫
  have h : Integrable f (weight M) ∧ (∫ x, f x ∂(weight M)) = 0 :=
    hM.radial_cutoff_firstVariation_weight c hR hφ hzero
  have : IsLocallyFiniteMeasure (weight M) := hM.1
  have hnorm : Continuous (fun x : Vec D => ‖x - c‖ ^ 2) := (continuous_id.sub continuous_const).norm.pow 2
  have hcont : Continuous g :=
    (continuous_const.mul (hφ.continuous.comp hnorm)).sub
      ((continuous_const.mul (hφ.continuous_deriv_one.comp hnorm)).mul hnorm)
  have hsupport : HasCompactSupport g := by
    refine (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport g) ?_
    apply closure_minimal ?_ isClosed_closedBall
    intro x hx
    by_contra hb
    have hdist : R < ‖x - c‖ := by simpa only [mem_closedBall, dist_eq_norm, not_le] using hb
    have hs : R ^ 2 < ‖x - c‖ ^ 2 := pow_lt_pow_left₀ hdist hR (by decide : (2 : ℕ) ≠ 0)
    have hz : φ (‖x - c‖ ^ 2) = 0 := hzero _ hs.le
    have he : φ =ᶠ[𝓝 (‖x - c‖ ^ 2)] (fun _ => 0) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact hzero t (le_of_lt (show R ^ 2 < t from ht))
    have hd : deriv φ (‖x - c‖ ^ 2) = 0 := ((hasDerivAt_const _ 0).congr_of_eventuallyEq he).deriv
    exact hx (show g x = 0 by simp [g, hz, hd])
  have hg : Integrable g (weight M) := hcont.integrable_of_hasCompactSupport hsupport
  have hsum (x : Vec D) : 0 ≤ g x + f x := by
    calc
      0 ≤ (-2 * deriv φ (‖x-c‖ ^ 2)) *
          (‖x-c‖ ^ 2 - ⟪x-c, tangentProjection (weight M).support x (x-c)⟫) :=
        mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (hdec _ (sq_nonneg _)))
          (tangentProjection_radial_energy_nonneg _ _ _)
      _ = g x + f x := by dsimp only [g, f]; ring
  have hnonneg : 0 ≤ ∫ x, (g + f) x ∂(weight M) := integral_nonneg hsum
  change 0 ≤ ∫ x, g x + f x ∂(weight M) at hnonneg
  rw [integral_add hg h.1, h.2, add_zero] at hnonneg
  exact hnonneg

end Schauder.Analyticity
