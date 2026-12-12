import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartLinearJacobian
import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.WeakCoordinateDivergence

/-! # Pointwise Euler–Lagrange equations for a stationary chart -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped Distributions ContDiff Topology

variable {N D : ℕ} {Ω : Set (Vec N)}

/-- The rank-one change of a frame obtained by varying its ith column
in a fixed ambient direction. -/
noncomputable def chartCoordinateVariation (i : Fin N) (w : Vec D) : Vec N →L[ℝ] Vec D :=
  (EuclideanSpace.proj i : Vec N →L[ℝ] ℝ).smulRight w

/-- A weak divergence identity with continuous source yields the same equation
pointwise throughout the open domain. -/
theorem sum_chartPartial_eq_of_weak_divergence (hΩ : IsOpen Ω)
    (G : Fin N → Vec N → ℝ) (hG : ∀ i, ContDiffOn ℝ 1 (G i) Ω)
    (S : Vec N → ℝ) (hS : ContinuousOn S Ω)
    (hweak : ∀ φ : Vec N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, ∑ i, chartPartial i φ x * G i x) = -(∫ x in Ω, φ x * S x)) :
    ∀ x ∈ Ω, ∑ i, chartPartial i (G i) x = S x :=
  sum_directionalDerivative_eq_of_weak_divergence (fun i : Fin N => EuclideanSpace.single i 1)
    hΩ G hG S hS hweak

/-- A continuously differentiable flux with zero pairing against all compactly
supported test gradients has zero classical divergence throughout the domain. -/
theorem sum_chartPartial_eq_zero_of_weak_divergence (hΩ : IsOpen Ω)
    (G : Fin N → Vec N → ℝ) (hG : ∀ i, ContDiffOn ℝ 1 (G i) Ω)
    (hweak : ∀ φ : Vec N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, ∑ i, chartPartial i φ x * G i x) = 0) :
    ∀ x ∈ Ω, ∑ i, chartPartial i (G i) x = 0 :=
  sum_chartPartial_eq_of_weak_divergence hΩ G hG (fun _ => 0) continuousOn_const
    fun φ hφ hc hs => by simpa using hweak φ hφ hc hs

private theorem smulRight_eq_sum_chartCoordinateVariation (L : Vec N →L[ℝ] ℝ) (w : Vec D) :
    L.smulRight w = ∑ i, L (EuclideanSpace.single i 1) • chartCoordinateVariation i w := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.ext
  intro j
  simp [chartCoordinateVariation, EuclideanSpace.basisFun_apply, EuclideanSpace.proj, PiLp.single_apply]

/-- A differentiable field of covectors on frames, weakly annihilating all
compactly supported variations, has divergence zero in each ambient direction. -/
theorem frameCovector_eulerLagrange (hΩ : IsOpen Ω)
    (P : Vec N → (Vec N →L[ℝ] Vec D) →L[ℝ] ℝ) (hP : ContDiffOn ℝ 1 P Ω)
    (hweak : ∀ V : Vec N → Vec D, ContDiff ℝ ∞ V → HasCompactSupport V → tsupport V ⊆ Ω →
      (∫ x in Ω, P x (fderiv ℝ V x)) = 0) (x : Vec N) (hx : x ∈ Ω) (w : Vec D) :
    ∑ i, chartPartial i (fun y => P y (chartCoordinateVariation i w)) x = 0 := by
  apply sum_chartPartial_eq_zero_of_weak_divergence hΩ
    (fun i y => P y (chartCoordinateVariation i w)) (fun i => hP.clm_apply contDiffOn_const) _ x hx
  intro φ hφ hφc hφs
  let V := fun y => φ y • w
  have hV : ContDiff ℝ ∞ V := hφ.smul contDiff_const
  have hts : tsupport V ⊆ tsupport φ := tsupport_smul_subset_left φ (fun _ => w)
  have hc : HasCompactSupport V := hφc.of_isClosed_subset (isClosed_tsupport _) hts
  refine (setIntegral_congr_fun hΩ.measurableSet (fun y _ => ?_)).trans (hweak V hV hc (hts.trans hφs))
  have hD : fderiv ℝ V y = (fderiv ℝ φ y).smulRight w :=
    ((hφ.differentiable (by simp) y).hasFDerivAt.smul_const w).fderiv
  rw [hD, smulRight_eq_sum_chartCoordinateVariation, map_sum]
  simp only [map_smul, smul_eq_mul, chartPartial]

/-- A regular chart stationary under independent compactly supported source
variations satisfies the divergence-form area equation at every point, in
every constant ambient direction. Its parametrization need only be C². -/
theorem regularChartJacobian_eulerLagrange (hΩ : IsOpen Ω) {f : Vec N → Vec D}
    (hf : ContDiffOn ℝ 2 f Ω) (hi : ∀ x ∈ Ω, Function.Injective (fderiv ℝ f x))
    (hweak : ∀ V : Vec N → Vec D, ContDiff ℝ ∞ V → HasCompactSupport V → tsupport V ⊆ Ω →
      (∫ x in Ω, fderiv ℝ regularChartJacobian (fderiv ℝ f x) (fderiv ℝ V x)) = 0)
    (x : Vec N) (hx : x ∈ Ω) (w : Vec D) :
    ∑ i, chartPartial i (fun y => fderiv ℝ regularChartJacobian (fderiv ℝ f y)
      (chartCoordinateVariation i w)) x = 0 := by
  apply frameCovector_eulerLagrange hΩ _ _ hweak x hx w
  intro z hz
  have hJ : ContDiffAt ℝ 2 regularChartJacobian (fderiv ℝ f z) :=
    (analyticAt_regularChartJacobian (hi z hz)).contDiffAt
  exact ((hJ.fderiv_right (by decide)).comp z
    ((hf.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (by decide))).contDiffWithinAt

end Schauder.Analyticity
