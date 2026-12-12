import Schauder.Analyticity.ProjectedSystem.AreaVariation.AreaSecondVariationUnderIntegral
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelIntegratedSliceArea

/-! # The model area Hessian in the three physical modes -/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

/-- Weighted chart contribution to the area difference from the model. The fixed
reference area drops out of both variations, including on an unbounded cylinder. -/
def simonModelAreaIncrement (A : LinkAtlas l Γ) (k : ℕ) (D : ℝ → Point n → Γ → Vec d)
    (i : Fin A.count) (t : ℝ) (z : Point n × Vec l) : ℝ :=
  z.1.1^(k-1) * (Real.sqrt (linkChartMetric (A.param i) z.2).det *
    (simonModelDisplacedAreaDensity A D z.1 i z.2 t - simonModelDisplacedAreaDensity A D z.1 i z.2 0))

/-- Base volume times Lebesgue measure on one cell of the link atlas. -/
def simonModelAreaCellMeasure (A : LinkAtlas l Γ) (Ω : Set (Vec n)) (i : Fin A.count) : Measure (Point n × Vec l) :=
  (volume.restrict (Ioi (0:ℝ) ×ˢ Ω)).prod ((volume : Measure (Vec l)).restrict (A.integrationCell i))

/-- Relative area of a genuine family of spatially differentiated displacements. -/
def simonModelAreaDifference (A : LinkAtlas l Γ) (k : ℕ) (Ω : Set (Vec n)) (D : ℝ → Point n → Γ → Vec d) (t : ℝ) : ℝ :=
  ∑ i : Fin A.count, ∫ z, simonModelAreaIncrement A k D i t z ∂simonModelAreaCellMeasure A Ω i

omit [CompactSpace Γ] in
/-- Differentiate the scalar area twice, then disintegrate each chart integral
to recover the weighted pointwise Gram Hessian on the same base cylinder. -/
theorem deriv_deriv_simonModelAreaDifference (A : LinkAtlas l Γ) (k : ℕ) (Ω : Set (Vec n))
    (D : ℝ → Point n → Γ → Vec d) {I : Set ℝ} (ho : IsOpen I) (hz : 0 ∈ I)
    (hdom : ∀ i, DominatedAreaVariation (simonModelAreaCellMeasure A Ω i) (simonModelAreaIncrement A k D i) I) :
    deriv (deriv (simonModelAreaDifference A k Ω D)) 0 =
      ∫ p in Ioi (0:ℝ) ×ˢ Ω, simonWeightedDisplacedAreaHessian A k D p := by
  let μ : Measure (Point n) := volume.restrict (Ioi (0:ℝ) ×ˢ Ω)
  let ν (i : Fin A.count) : Measure (Vec l) := volume.restrict (A.integrationCell i)
  let F := simonModelAreaIncrement A k D
  let Q i (z : Point n × Vec l) := deriv (deriv (fun t => F i t z)) 0
  have hQ (i : Fin A.count) : Integrable (Q i) (μ.prod (ν i)) := by
    obtain ⟨g,hg,hbound⟩ := (hdom i).second_bound
    exact hg.mono' ((hdom i).second_measurable 0 hz) (hbound.mono fun z h => h 0 hz)
  have hformula (i : Fin A.count) (p : Point n) (x : Vec l) : Q i (p,x) =
      p.1^(k-1) * (Real.sqrt (linkChartMetric (A.param i) x).det * simonModelDisplacedAreaHessian A D p i x) := by
    simp only [Q,F,simonModelAreaIncrement,simonModelDisplacedAreaHessian,deriv_const_mul_field',
      deriv_const_mul_field,deriv_sub_const_fun]
  calc
    _ = ∑ i, ∫ z, Q i z ∂(μ.prod (ν i)) :=
      (hasDerivAt_deriv_sum_integral_area (simonModelAreaCellMeasure A Ω) F ho hz hdom).deriv
    _ = ∑ i, ∫ p, ∫ x, Q i (p,x) ∂ν i ∂μ := Finset.sum_congr rfl fun i _ => integral_prod _ (hQ i)
    _ = ∫ p, ∑ i, ∫ x, Q i (p,x) ∂ν i ∂μ := (integral_finsetSum _ fun i _ => (hQ i).integral_prod_left).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      simp only [hformula,integral_const_mul,← Finset.mul_sum,simonWeightedDisplacedAreaHessian,ν]

/-- Quadratic area formula of the manuscript for a simultaneous variation of
translation, normalized link label, and high normal height on a positive cylinder. -/
theorem HasSimonGaugeModelGeometry.deriv_deriv_modelArea_three_modes
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k = l+1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (h : Point n → SmoothNormalSection A) (hH : ∀ p θ, H p θ = ((h p).val θ).val)
    (hh : ∀ p, is_high_link_section A k (smoothLinkSobolev A hs 0 (h p)))
    (ha : Differentiable ℝ a) (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport b)
    (hsupp : ∀ p ∈ tsupport b, 0 < p.1) (hHd : Differentiable ℝ H)
    (hd : Differentiable ℝ (fun p => (smoothLinkSobolev A hs 0 (h p)).val)) (Ω : Set (Vec n))
    (hreg : SimonModelDisplacementRegularity A (simonModelSliceDisplacement v a b H))
    (hcell : ∀ p : Point n, 0 < p.1 → ∀ i : Fin A.count, IntegrableOn (fun x =>
      Real.sqrt (linkChartMetric (A.param i) x).det *
        simonModelDisplacedAreaHessian A (simonModelSliceDisplacement v a b H) p i x)
      (A.integrationCell i) (volume : Measure (Vec l)))
    (harea : IntegrableOn (simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v a b H)) (Ioi 0 ×ˢ Ω))
    (hi : IntegrableOn (simonConeNormalIndexDensity A hs a b h) (Ioi 0 ×ˢ Ω))
    (hat : IntegrableOn (simonModelTranslationEnergyDensity A hs k a) (Ioi 0 ×ˢ Ω))
    (hhi : IntegrableOn (simonModelHighEnergyDensity A hs k h) (Ioi 0 ×ˢ Ω))
    {I : Set ℝ} (ho : IsOpen I) (hz : 0 ∈ I) (hdom : ∀ i, DominatedAreaVariation
      (simonModelAreaCellMeasure A Ω i) (simonModelAreaIncrement A k (simonModelSliceDisplacement v a b H) i) I) :
    deriv (deriv (simonModelAreaDifference A k Ω (simonModelSliceDisplacement v a b H))) 0 =
      (∫ p in Ioi (0:ℝ) ×ˢ Ω, simonModelTranslationEnergyDensity A hs k a p) +
      (∫ p in Ioi (0:ℝ) ×ˢ Ω, p.1^(k+1) * ∑ j, ‖dirDeriv (coordDir n j) b p‖^2) +
      ∫ p in Ioi (0:ℝ) ×ˢ Ω, simonModelHighEnergyDensity A hs k h p := by
  rw [deriv_deriv_simonModelAreaDifference A k Ω _ ho hz hdom]
  exact hg.integral_simonWeightedDisplacedAreaHessian hU h₀ hv hmin hk hkl a b H h hH hh ha hb hc hsupp hHd hd
    Ω hreg hcell harea hi hat hhi

end
end Schauder.Analyticity
