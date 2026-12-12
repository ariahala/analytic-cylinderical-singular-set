import Schauder.Analyticity.ProjectedSystem.AreaVariation.StationaryRegularPatch
import Schauder.Analyticity.Foundations.ModelCone.RegularImmersionTangentPlane
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAreaFormula
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAreaChangeVariables
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartJacobianVariation

/-! # The stationary first variation in a regular Euclidean parametrization -/

namespace Schauder.Analyticity

open Set MeasureTheory Filter
open scoped Topology

variable {N D : ℕ} {Ω B : Set (Vec N)} {f : Vec N → Vec D} {M : VarifoldMeasure D}

/-- On a regularly parametrized piece of a stationary surface, integrating
the tangential divergence with the chart Gram Jacobian gives zero. The
localization is on the ambient support of the test field. -/
theorem IsMultiplicityOneStationary.firstVariation_regularChart
    (hM : IsMultiplicityOneStationary N M)
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (hi : InjOn f Ω)
    (hrank : ∀ x ∈ Ω, Function.Injective (fderiv ℝ f x))
    (hreg : MapsTo f Ω (regularSet N (weight M).support))
    (hB : MeasurableSet B) (hBΩ : B ⊆ Ω) (X : Vec D → Vec D)
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (hloc : regularSet N (weight M).support ∩ tsupport X ⊆ f '' B) :
    let j := fun x => regularChartJacobian (fderiv ℝ f x) * LinearMap.trace ℝ (Vec D)
      (((fderiv ℝ X (f x)).comp (fderiv ℝ f x).range.starProjection).toLinearMap)
    IntegrableOn j B ∧ (∫ x in B, j x) = 0 := by
  intro j
  let g (y : Vec D) := LinearMap.trace ℝ (Vec D)
    (((fderiv ℝ X y).comp (tangentProjection (weight M).support y)).toLinearMap)
  have hp := hM.firstVariation_regularPatch
    (hreg.image_subset.trans' (image_mono hBΩ)) X hX hc hloc
  have harea := fun T hT hTΩ => hausdorffArea_image_eq_withDensity_regularChartJacobian
    hΩ hf hi hrank (B := T) hT hTΩ
  have htest : EqOn j (fun x => regularChartJacobian (fderiv ℝ f x) • g (f x)) B := by
    intro x hx
    have hxΩ := hBΩ hx
    have hs : ∀ᶠ y in 𝓝 x, f y ∈ (weight M).support :=
      mem_of_superset (hΩ.mem_nhds hxΩ) (fun y hy => (hreg hy).choose)
    have htan := tangentProjection_eq_starProjection_of_regularImmersion (by simp [Vec] : Module.finrank ℝ (Vec N) = N)
      ((hf.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt one_ne_zero) (hrank x hxΩ) hs (hreg hxΩ)
    simp only [j,g,htan,smul_eq_mul]
  have h_int := (integrableOn_image_iff_integrableOn_regularChartJacobian_smul hf.continuousOn hi
    harea hB hBΩ g).mp hp.1
  have h_eq := integral_image_eq_integral_regularChartJacobian_smul hf.continuousOn hi
    harea hB hBΩ g
  exact ⟨h_int.congr_fun htest.symm hB,
    (setIntegral_congr_fun hB htest).trans (h_eq.symm.trans hp.2)⟩

/-- The spatial differential of the ambient variation of a parametrization
has pointwise Jacobian derivative equal to the integrand above. -/
theorem hasDerivAt_regularImmersionJacobian_ambientVariation
    {x : Vec N} (hf : DifferentiableAt ℝ f x) (hi : Function.Injective (fderiv ℝ f x))
    (X : Vec D → Vec D) (hX : DifferentiableAt ℝ X (f x)) :
    HasDerivAt (fun t : ℝ => regularChartJacobian (fderiv ℝ (fun a => f a + t • X (f a)) x))
      (regularChartJacobian (fderiv ℝ f x) * LinearMap.trace ℝ (Vec D)
        (((fderiv ℝ X (f x)).comp (fderiv ℝ f x).range.starProjection).toLinearMap)) 0 := by
  have hsp (t : ℝ) :
      fderiv ℝ (fun a => f a + t • X (f a)) x =
        ((1 : PlaneMatrix D) + t • fderiv ℝ X (f x)).comp (fderiv ℝ f x) := by
    have h := (hf.hasFDerivAt.add ((hX.hasFDerivAt.comp x hf.hasFDerivAt).const_smul t)).fderiv
    exact h.trans (by ext v; simp)
  simpa only [hsp] using hasDerivAt_regularChartJacobian_ambient (fderiv ℝ f x) hi (fderiv ℝ X (f x))

/-- On each localized source piece, the integral of the pointwise first
variation of the actual deformed chart Jacobian vanishes. -/
theorem IsMultiplicityOneStationary.integral_deriv_regularChartJacobian_eq_zero
    (hM : IsMultiplicityOneStationary N M)
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (hi : InjOn f Ω)
    (hrank : ∀ x ∈ Ω, Function.Injective (fderiv ℝ f x))
    (hreg : MapsTo f Ω (regularSet N (weight M).support))
    (hB : MeasurableSet B) (hBΩ : B ⊆ Ω) (X : Vec D → Vec D)
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (hloc : regularSet N (weight M).support ∩ tsupport X ⊆ f '' B) :
    (∫ x in B, deriv (fun t : ℝ => regularChartJacobian
      (fderiv ℝ (fun a => f a+t • X (f a)) x)) 0) = 0 := by
  apply Eq.trans _ (hM.firstVariation_regularChart hΩ hf hi hrank hreg hB hBΩ X hX hc hloc).2
  apply setIntegral_congr_fun hB
  intro x hx
  exact (hasDerivAt_regularImmersionJacobian_ambientVariation
    ((hf.contDiffAt (hΩ.mem_nhds (hBΩ hx))).differentiableAt one_ne_zero)
    (hrank x (hBΩ hx)) X (hX.differentiable one_ne_zero (f x))).deriv

end Schauder.Analyticity
