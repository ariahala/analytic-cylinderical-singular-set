import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Schauder.Geometry.Link.Charts.LinkCharts

/-! Coordinate chain rules for the two-jet of spherical normalization. -/

namespace Schauder.Analyticity

open Filter
open scoped InnerProductSpace Topology

noncomputable section

variable {d l : ℕ}

/-- The first coordinate jet after radial normalization, given the inverse
radius `c`, ambient position `Y`, and coordinate derivative `G`. -/
def sphericalNormalizationFirstChartJet (c : ℝ) (Y G : Vec d) : Vec d :=
  c • G - (c ^ 3 * ⟪Y, G⟫_ℝ) • Y

/-- The second coordinate jet after radial normalization. `Gₐ` and `Gᵦ`
are the ambient first derivatives, and `H` is their mixed second derivative. -/
def sphericalNormalizationSecondChartJet (c : ℝ) (Y Gₐ Gᵦ H : Vec d) : Vec d :=
  c • H - (c ^ 3 * ⟪Y, Gₐ⟫_ℝ) • Gᵦ - (c ^ 3 * ⟪Y, Gᵦ⟫_ℝ) • Gₐ -
    (c ^ 3 * (⟪Y, H⟫_ℝ + ⟪Gₐ, Gᵦ⟫_ℝ)) • Y +
    (3 * c ^ 5 * ⟪Y, Gₐ⟫_ℝ * ⟪Y, Gᵦ⟫_ℝ) • Y

private def chartLine (p : Vec l) (a : Fin l) (t : ℝ) : Vec l :=
  p + t • EuclideanSpace.single a 1

@[simp] private theorem chartLine_zero (p : Vec l) (a : Fin l) : chartLine p a 0 = p := by
  simp [chartLine]

private theorem hasDerivAt_chartLine (p : Vec l) (a : Fin l) :
    HasDerivAt (chartLine p a) (EuclideanSpace.single a 1) 0 := by
  change HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single a 1) (EuclideanSpace.single a 1) 0
  simpa only [id_eq, one_smul] using!
    ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single a (1 : ℝ))).const_add p

private theorem hasDerivAt_chartLine_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec l → E} {p : Vec l} (hf : DifferentiableAt ℝ f p) (a : Fin l) :
    HasDerivAt (fun t => f (chartLine p a t)) (chartPartial a f p) 0 := by
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_chartLine p a) (chartLine_zero p a).symm

private theorem hasDerivAt_inverse_norm {f : ℝ → Vec d} {f' : Vec d} {t : ℝ}
    (hf : HasDerivAt f f' t) (hn : ‖f t‖ ≠ 0) :
    HasDerivAt (fun s => ‖f s‖⁻¹) (-‖f t‖⁻¹ ^ 3 * ⟪f t, f'⟫_ℝ) t := by
  have hSqrt := hf.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hSqrt
  have hInv := hSqrt.inv hn
  convert hInv using 1
  field_simp [hn]

/-- The first chart derivative of radial normalization is the first-jet
formula whenever the ambient chart position is nonzero. -/
theorem chartPartial_sphericalNormalization {Y : Vec l → Vec d} {p : Vec l}
    (hY : DifferentiableAt ℝ Y p) (hp : Y p ≠ 0) (a : Fin l) :
    chartPartial a (fun q => ‖Y q‖⁻¹ • Y q) p =
      sphericalNormalizationFirstChartJet ‖Y p‖⁻¹ (Y p) (chartPartial a Y p) := by
  have hLine := hasDerivAt_chartLine_comp hY a
  have hNorm : ‖Y (chartLine p a 0)‖ ≠ 0 := by
    simpa only [chartLine_zero] using norm_ne_zero_iff.mpr hp
  have hScale := hasDerivAt_inverse_norm hLine hNorm
  have hRadial : DifferentiableAt ℝ (fun q => ‖Y q‖⁻¹ • Y q) p :=
    ((hY.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul hY
  have h := (hasDerivAt_chartLine_comp hRadial a).unique (hScale.smul hLine)
  simpa only [chartLine_zero, sphericalNormalizationFirstChartJet, neg_mul, neg_smul,
    sub_eq_add_neg] using h

/-- The mixed second chart derivative of radial normalization is the
second-jet formula at any nonzero `C²` ambient position. -/
theorem chartPartial_chartPartial_sphericalNormalization {Y : Vec l → Vec d} {p : Vec l}
    (hY : ContDiffAt ℝ 2 Y p) (hp : Y p ≠ 0) (a b : Fin l) :
    chartPartial a (chartPartial b (fun q => ‖Y q‖⁻¹ • Y q)) p =
      sphericalNormalizationSecondChartJet ‖Y p‖⁻¹ (Y p) (chartPartial a Y p)
        (chartPartial b Y p) (chartPartial a (chartPartial b Y) p) := by
  let C (q : Vec l) := ‖Y q‖⁻¹
  let G := chartPartial b Y
  let F (q : Vec l) := C q • Y q
  let s := chartLine p a
  have hAt : DifferentiableAt ℝ Y p := hY.differentiableAt (by norm_num)
  have hF : ContDiffAt ℝ 2 F p := ((hY.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul hY
  have hDifferentiablePartial {Z : Vec l → Vec d} (hZ : ContDiffAt ℝ 2 Z p) :
      DifferentiableAt ℝ (chartPartial b Z) p := by
    exact ((hZ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hYLine : HasDerivAt (fun t => Y (s t)) (chartPartial a Y p) 0 := hasDerivAt_chartLine_comp hAt a
  have hGLine : HasDerivAt (fun t => G (s t)) (chartPartial a G p) 0 :=
    hasDerivAt_chartLine_comp (hDifferentiablePartial hY) a
  have hCLine : HasDerivAt (fun t => C (s t)) (-C p ^ 3 * ⟪Y p, chartPartial a Y p⟫_ℝ) 0 := by
    have hn : ‖Y (s 0)‖ ≠ 0 := by simpa only [s, chartLine_zero] using norm_ne_zero_iff.mpr hp
    simpa only [s, chartLine_zero, C] using hasDerivAt_inverse_norm hYLine hn
  have hNear : ∀ᶠ q in 𝓝 p, chartPartial b F q = sphericalNormalizationFirstChartJet (C q) (Y q) (G q) := by
    have hNonzero := hY.continuousAt.eventually_ne hp
    filter_upwards [hY.eventually (by simp), hNonzero] with q hq hqn
    exact chartPartial_sphericalNormalization (hq.differentiableAt (by norm_num)) hqn b
  have hs : Tendsto s (𝓝 0) (𝓝 p) := by
    have hLine : Tendsto (chartLine p a) (𝓝 0) (𝓝 (chartLine p a 0)) :=
      (hasDerivAt_chartLine p a).continuousAt
    rwa [chartLine_zero p a] at hLine
  have hFormula := (hCLine.smul hGLine).sub (((hCLine.pow 3).mul (hYLine.inner ℝ hGLine)).smul hYLine)
  have hFLine := hasDerivAt_chartLine_comp (hDifferentiablePartial hF) a
  have h := (hFLine.congr_of_eventuallyEq ((hs.eventually hNear).mono fun _ ht => ht.symm)).unique hFormula
  change chartPartial a (chartPartial b F) p = _ at h ⊢
  rw [h]
  simp only [s, chartLine_zero, sphericalNormalizationSecondChartJet, G, C, Pi.mul_apply, Pi.pow_apply]
  module

end

end Schauder.Analyticity
