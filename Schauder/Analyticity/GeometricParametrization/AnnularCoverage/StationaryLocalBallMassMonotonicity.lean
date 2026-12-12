import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryBallMassMonotonicity

/-! # Local stationary monotonicity on concentric balls -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

open private trace_fderiv_radialCutoff hasCompactSupport_radialCutoff contDiff_radialCutoff from
  Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryRadialCutoff
open private radialCutoffArgument normalizedMassDerivativeIntegrand from
  Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySmoothedMass
open private ballCutoff ballCutoff_zero tendsto_smoothedNormalizedMass_ball from
  Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryBallMassMonotonicity

variable {D : ℕ}

/-- Vanishing first variation for compactly supported C¹ fields whose
closed support lies in the prescribed region. -/
def StationaryOn (M : VarifoldMeasure D) (Ω : Set (Vec D)) : Prop :=
  ∀ X : Vec D → Vec D, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ Ω →
    let divergence := fun z : Vec D × PlaneMatrix D =>
      LinearMap.trace ℝ (Vec D) (((fderiv ℝ X z.1).comp z.2).toLinearMap)
    Integrable divergence M ∧ (∫ z, divergence z ∂M) = 0

theorem Stationary.stationaryOn {M : VarifoldMeasure D} (hM : Stationary M) (Ω : Set (Vec D)) :
    StationaryOn M Ω := fun X hX hc _ => hM X hX hc

theorem StationaryOn.mono {M : VarifoldMeasure D} {Ω U : Set (Vec D)} (hM : StationaryOn M Ω)
    (hU : U ⊆ Ω) : StationaryOn M U := fun X hX hc hs => hM X hX hc (hs.trans hU)

/-- Multiplicity-one stationary varifolds are almost everywhere carried by
trace-`N` projection planes of operator norm at most one. -/
theorem IsMultiplicityOneStationary.ae_trace_eq_and_norm_le {N : ℕ} {M : VarifoldMeasure D}
    (hM : IsMultiplicityOneStationary N M) :
    ∀ᵐ z ∂M, LinearMap.trace ℝ (Vec D) z.2.toLinearMap = (N : ℝ) ∧ ‖z.2‖ ≤ 1 := by
  let S := (weight M).support
  let μ := (hausdorffArea N).restrict (regularSet N S)
  let F (x : Vec D) := (x, tangentProjection S x)
  let tr := (LinearMap.trace ℝ (Vec D)).comp (ContinuousLinearMap.coeLM ℝ)
  have htr : Continuous (fun z : Vec D × PlaneMatrix D =>
      LinearMap.trace ℝ (Vec D) z.2.toLinearMap) :=
    tr.continuous_of_finiteDimensional.comp continuous_snd
  have hF : AEMeasurable F μ := aemeasurable_id.prodMk
    (aemeasurable_tangentProjection_restrict_regularSet N (weight M).isClosed_support)
  have hmeas : MeasurableSet {z : Vec D × PlaneMatrix D |
      LinearMap.trace ℝ (Vec D) z.2.toLinearMap = (N : ℝ) ∧ ‖z.2‖ ≤ 1} :=
    ((isClosed_eq htr continuous_const).inter (isClosed_le continuous_snd.norm continuous_const)).measurableSet
  rw [show M = μ.map F from hM.2.1, ae_map_iff hF hmeas]
  filter_upwards [ae_restrict_mem (μ := hausdorffArea N)
    (measurableSet_regularSet N (weight M).isClosed_support.measurableSet)] with x hx
  refine ⟨tangentProjection_trace_eq_of_mem_regularSet hx, ?_⟩
  apply (tangentProjection S x).opNorm_le_bound zero_le_one
  intro v
  change ‖(Submodule.span ℝ (tangentConeAt ℝ S x)).starProjection v‖ ≤ 1 * ‖v‖
  simpa only [one_mul] using (Submodule.span ℝ (tangentConeAt ℝ S x)).norm_starProjection_apply_le v

private theorem tsupport_radialCutoff_subset {Y : Type*} [Zero Y] (c : Vec D) {r : ℝ}
    (hr : 0 ≤ r) {g : Vec D → Y} (hg : ∀ x, r ^ 2 < ‖x - c‖ ^ 2 → g x = 0) :
    tsupport g ⊆ closedBall c r := by
  apply closure_minimal ?_ isClosed_closedBall
  intro x hx
  by_contra hb
  have hdist : r < ‖x - c‖ := by simpa only [mem_closedBall, dist_eq_norm, not_le] using hb
  exact hx (hg x (pow_lt_pow_left₀ hdist hr (by decide : (2 : ℕ) ≠ 0)))

private theorem StationaryOn.radial_cutoff_scaling_integral_nonneg
    {N : ℕ} {M : VarifoldMeasure D} {Ω : Set (Vec D)} (hM : StationaryOn M Ω)
    [IsLocallyFiniteMeasure (weight M)]
    (hplane : ∀ᵐ z ∂M, LinearMap.trace ℝ (Vec D) z.2.toLinearMap = (N : ℝ) ∧ ‖z.2‖ ≤ 1)
    (c : Vec D) {r : ℝ} (hr : 0 ≤ r) (hball : closedBall c r ⊆ Ω)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hzero : ∀ t, r ^ 2 ≤ t → φ t = 0)
    (hdec : ∀ t, 0 ≤ t → deriv φ t ≤ 0) :
    0 ≤ ∫ x, (-(N : ℝ)) * φ (‖x - c‖ ^ 2) - 2 * deriv φ (‖x - c‖ ^ 2) * ‖x - c‖ ^ 2 ∂(weight M) := by
  let X (x : Vec D) := φ (‖x - c‖ ^ 2) • (x - c)
  let g (x : Vec D) := (-(N : ℝ)) * φ (‖x - c‖ ^ 2) - 2 * deriv φ (‖x - c‖ ^ 2) * ‖x - c‖ ^ 2
  let f (z : Vec D × PlaneMatrix D) :=
    LinearMap.trace ℝ (Vec D) (((fderiv ℝ X z.1).comp z.2).toLinearMap)
  have hX : tsupport X ⊆ closedBall c r := tsupport_radialCutoff_subset c hr fun x hx => by
    simp only [X, hzero _ hx.le, zero_smul]
  have hf : Integrable f M ∧ (∫ z, f z ∂M) = 0 :=
    hM X (contDiff_radialCutoff c hφ) (hasCompactSupport_radialCutoff c hr hzero) (hX.trans hball)
  have hnorm : Continuous (fun x : Vec D => ‖x - c‖ ^ 2) := (continuous_id.sub continuous_const).norm.pow 2
  have hcont : Continuous g :=
    (continuous_const.mul (hφ.continuous.comp hnorm)).sub
      ((continuous_const.mul (hφ.continuous_deriv_one.comp hnorm)).mul hnorm)
  have hgs : tsupport g ⊆ closedBall c r := tsupport_radialCutoff_subset c hr fun x hx => by
    have he : φ =ᶠ[𝓝 (‖x - c‖ ^ 2)] (fun _ => 0) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact hzero t (le_of_lt (show r ^ 2 < t from ht))
    have hd : deriv φ (‖x - c‖ ^ 2) = 0 := ((hasDerivAt_const _ 0).congr_of_eventuallyEq he).deriv
    simp only [g, hzero _ hx.le, hd, mul_zero, zero_mul, sub_zero]
  have hg : Integrable g (weight M) :=
    hcont.integrable_of_hasCompactSupport ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport g) hgs)
  have hsum : ∀ᵐ z ∂M, 0 ≤ g z.1 + f z := by
    filter_upwards [hplane] with z hz
    have he : ⟪z.1-c, z.2 (z.1-c)⟫ ≤ ‖z.1-c‖ ^ 2 := by
      calc
        _ ≤ ‖z.1-c‖ * ‖z.2 (z.1-c)‖ := real_inner_le_norm _ _
        _ ≤ ‖z.1-c‖ * ‖z.1-c‖ := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact (z.2.le_opNorm _).trans
            ((mul_le_mul_of_nonneg_right hz.2 (norm_nonneg _)).trans_eq (one_mul _))
        _ = _ := (pow_two _).symm
    calc
      0 ≤ (-2 * deriv φ (‖z.1-c‖ ^ 2)) * (‖z.1-c‖ ^ 2 - ⟪z.1-c, z.2 (z.1-c)⟫) :=
        mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (hdec _ (sq_nonneg _))) (sub_nonneg.mpr he)
      _ = g z.1 + f z := by
        change _ = g z.1 + LinearMap.trace ℝ (Vec D) (((fderiv ℝ X z.1).comp z.2).toLinearMap)
        rw [trace_fderiv_radialCutoff c z.1 z.2 hφ, hz.1]
        dsimp only [g]
        ring
  have hInt : 0 ≤ ∫ z, g z.1 + f z ∂M := integral_nonneg_of_ae hsum
  have hgM : Integrable (fun z : Vec D × PlaneMatrix D => g z.1) M := hg.comp_measurable measurable_fst
  rw [integral_add hgM hf.1, hf.2, add_zero] at hInt
  change 0 ≤ ∫ x, g x ∂(weight M)
  rw [weight, integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
  exact hInt

private theorem StationaryOn.monotoneOn_smoothedNormalizedMass_ball
    {N : ℕ} {M : VarifoldMeasure D} (c : Vec D) {R : ℝ} (hM : StationaryOn M (ball c R))
    [IsLocallyFiniteMeasure (weight M)]
    (hplane : ∀ᵐ z ∂M, LinearMap.trace ℝ (Vec D) z.2.toLinearMap = (N : ℝ) ∧ ‖z.2‖ ≤ 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hzero : ∀ t, 1 ≤ t → φ t = 0)
    (hdec : ∀ t, 0 ≤ t → deriv φ t ≤ 0) :
    MonotoneOn (smoothedNormalizedMass N (weight M) c φ) (Ioo 0 R) := by
  have hmass ρ (hρ : ρ ∈ Ioo (0 : ℝ) R) := hasDerivAt_smoothedNormalizedMass N (weight M) c hφ hzero hρ.1
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun ρ hρ => (hmass ρ hρ).continuousAt.continuousWithinAt)
    (fun ρ hρ => (hmass ρ (interior_subset hρ)).differentiableAt.differentiableWithinAt)
  intro ρ hρ
  have hρ' : ρ ∈ Ioo (0 : ℝ) R := interior_subset hρ
  rw [(hmass ρ hρ').deriv]
  let ψ (t : ℝ) := φ (t / ρ ^ 2)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_id.div_const _)
  have hψ₀ (t : ℝ) (ht : ρ ^ 2 ≤ t) : ψ t = 0 :=
    hzero _ ((le_div_iff₀ (sq_pos_of_pos hρ'.1)).mpr (by simpa only [one_mul] using ht))
  have hψ' (t : ℝ) : deriv ψ t = deriv φ (t / ρ ^ 2) / ρ ^ 2 := by
    have hdiv : HasDerivAt (fun s : ℝ => s / ρ ^ 2) (1 / ρ ^ 2) t := (hasDerivAt_id t).div_const _
    have hder : HasDerivAt φ (deriv φ (t / ρ ^ 2)) (t / ρ ^ 2) :=
      (hφ.differentiable (by simp) _).hasDerivAt
    have hd := (hder.comp t hdiv).deriv
    change deriv ψ t = deriv φ (t / ρ ^ 2) * (1 / ρ ^ 2) at hd
    simpa only [mul_one_div] using hd
  have hψdec (t : ℝ) (ht : 0 ≤ t) : deriv ψ t ≤ 0 := by
    rw [hψ' t]
    exact div_nonpos_of_nonpos_of_nonneg (hdec _ (div_nonneg ht (sq_nonneg _))) (sq_nonneg _)
  have hball : closedBall c ρ ⊆ ball c R := fun _ hx => (mem_closedBall.mp hx).trans_lt hρ'.2
  have hscale := hM.radial_cutoff_scaling_integral_nonneg hplane c hρ'.1.le hball hψ hψ₀ hψdec
  have heq : (∫ x, normalizedMassDerivativeIntegrand N c φ ρ x ∂(weight M)) =
      ρ ^ (-(N : ℤ) - 1) * (∫ x, (-(N : ℝ)) * ψ (‖x - c‖ ^ 2) -
        2 * deriv ψ (‖x - c‖ ^ 2) * ‖x - c‖ ^ 2 ∂(weight M)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [hψ']
    dsimp only [normalizedMassDerivativeIntegrand, radialCutoffArgument, ψ]
    ring
  rw [heq]
  exact mul_nonneg (zpow_nonneg hρ'.1.le _) hscale

/-- Local stationarity gives normalized mass monotonicity for positive
concentric radii strictly inside the stationary ball. The almost-everywhere
plane conditions are inherited by submeasures of a varifold with those planes. -/
theorem StationaryOn.monotoneOn_normalizedBallMass {N : ℕ} {M : VarifoldMeasure D}
    (c : Vec D) {R : ℝ} (hM : StationaryOn M (ball c R)) [IsLocallyFiniteMeasure (weight M)]
    (hplane : ∀ᵐ z ∂M, LinearMap.trace ℝ (Vec D) z.2.toLinearMap = (N : ℝ) ∧ ‖z.2‖ ≤ 1) :
    MonotoneOn (fun ρ : ℝ => ρ ^ (-(N : ℤ)) * (weight M).real (ball c ρ)) (Ioo 0 R) := by
  intro r hr R' hR' hrR'
  have hmono (j : ℕ) : Antitone (ballCutoff j) := fun x y hxy =>
    Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (sub_le_sub_left hxy 1) (by positivity))
  have hsmooth (j : ℕ) : ContDiff ℝ 1 (ballCutoff j) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  exact le_of_tendsto_of_tendsto
    (tendsto_smoothedNormalizedMass_ball N (weight M) c hr.1) (tendsto_smoothedNormalizedMass_ball N (weight M) c hR'.1)
    (Eventually.of_forall fun j =>
      (hM.monotoneOn_smoothedNormalizedMass_ball c hplane (hsmooth j) (fun _ => ballCutoff_zero j)
        (fun _ _ => (hmono j).deriv_nonpos)) hr hR' hrR')

end Schauder.Analyticity

