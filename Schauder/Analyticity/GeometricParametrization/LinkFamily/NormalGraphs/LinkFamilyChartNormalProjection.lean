import Mathlib.Analysis.InnerProductSpace.ProdL2
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalProjection
import Schauder.Geometry.Link.Charts.LinkTangentFiber

/-!
# Moving spherical normal projection in link charts

The radial vector and the chart differential determine the moving normal fiber.
Their combined differential uses the Euclidean product norm so that the range
projection formula applies to the actual radial and tangential coordinates.
-/

namespace Schauder.Analyticity

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

/-- Combine the radial vector and chart differential into the differential
of the cone parametrization at unit radius. -/
def sphericalChartRadialDifferential (l d : ℕ) :
    (Vec d × (Vec l →L[ℝ] Vec d)) →L[ℝ] (WithLp 2 (ℝ × Vec l) →L[ℝ] Vec d) :=
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Vec l)).toContinuousLinearMap
  let radial := (ContinuousLinearMap.fst ℝ ℝ (Vec l)).comp e
  let tangent := (ContinuousLinearMap.snd ℝ ℝ (Vec l)).comp e
  ((smulRightL ℝ (WithLp 2 (ℝ × Vec l)) (Vec d)) radial).comp
      (ContinuousLinearMap.fst ℝ (Vec d) (Vec l →L[ℝ] Vec d)) +
    ((compL ℝ (WithLp 2 (ℝ × Vec l)) (Vec l) (Vec d)).flip tangent).comp
      (ContinuousLinearMap.snd ℝ (Vec d) (Vec l →L[ℝ] Vec d))

variable {l d : ℕ} {Γ : Set (Vec d)}

theorem sphericalChartRadialDifferential_apply (θ : Vec d) (D : Vec l →L[ℝ] Vec d)
    (z : WithLp 2 (ℝ × Vec l)) :
    sphericalChartRadialDifferential l d (θ, D) z = z.ofLp.1 • θ + D z.ofLp.2 := by
  rfl

/-- The augmented chart differential spans precisely the radial and chart
tangent directions. -/
theorem range_sphericalChartRadialDifferential (θ : Vec d) (D : Vec l →L[ℝ] Vec d) :
    (sphericalChartRadialDifferential l d (θ, D)).range = (ℝ ∙ θ) ⊔ D.range := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    change sphericalChartRadialDifferential l d (θ, D) z ∈ (ℝ ∙ θ) ⊔ D.range
    rw [sphericalChartRadialDifferential_apply]
    exact Submodule.mem_sup.mpr
      ⟨_, Submodule.mem_span_singleton.mpr ⟨z.ofLp.1, rfl⟩, _, ⟨z.ofLp.2, rfl⟩, rfl⟩
  · intro hw
    obtain ⟨u, hu, _, ⟨v, rfl⟩, huv⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    refine ⟨WithLp.toLp 2 (a, v), ?_⟩
    change sphericalChartRadialDifferential l d (θ, D) (WithLp.toLp 2 (a, v)) = w
    simpa only [sphericalChartRadialDifferential_apply, WithLp.ofLp_toLp,
      ContinuousLinearMap.coe_coe] using huv

/-- In a regular spherical chart the radial vector is independent of the
chart tangent directions. -/
theorem injective_sphericalChartRadialDifferential (θ : Vec d) (D : Vec l →L[ℝ] Vec d)
    (hθ : ‖θ‖ = 1) (hD : Function.Injective D) (horth : ∀ v, ⟪θ, D v⟫_ℝ = 0) :
    Function.Injective (sphericalChartRadialDifferential l d (θ, D)) := by
  let B := sphericalChartRadialDifferential l d (θ, D)
  intro x y hxy
  have hzero : B (x - y) = 0 := by
    rw [map_sub, show B x = B y from hxy, sub_self]
  let z := (x - y).ofLp
  have hz : z.1 • θ + D z.2 = 0 := by
    dsimp only [B] at hzero
    rwa [sphericalChartRadialDifferential_apply] at hzero
  have hrad : z.1 = 0 := by
    have h := congrArg (fun w : Vec d => ⟪θ, w⟫_ℝ) hz
    change ⟪θ, z.1 • θ + D z.2⟫_ℝ = ⟪θ, 0⟫_ℝ at h
    simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hθ,
      one_pow, mul_one, horth, add_zero, inner_zero_right] using h
  have htan : z.2 = 0 := hD <| by
    simpa only [hrad, zero_smul, zero_add, map_zero] using hz
  apply sub_eq_zero.mp
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Vec l)).injective
  change z = (0, 0)
  exact Prod.ext hrad htan

/-- The moving normal projection is analytic as a function of the position
and first derivative of a regular spherical chart. -/
theorem analyticAt_sphericalChartNormalProjection (θ : Vec d) (D : Vec l →L[ℝ] Vec d)
    (hθ : ‖θ‖ = 1) (hD : Function.Injective D) (horth : ∀ v, ⟪θ, D v⟫_ℝ = 0) :
    AnalyticAt ℝ (fun z : Vec d × (Vec l →L[ℝ] Vec d) =>
      (sphericalChartRadialDifferential l d z).rangeᗮ.starProjection) (θ, D) :=
  (analyticAt_starProjection_orthogonal_range
    (injective_sphericalChartRadialDifferential θ D hθ hD horth)).comp
      ((sphericalChartRadialDifferential l d).analyticAt (θ, D))

/-- Identify the curve-defined normal fiber in the atlas with the range
complement used by the analytic projection formula. -/
theorem sphericalNormalFiber_eq_orthogonal_radialChartDerivative (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    sphericalNormalFiber Γ (A.param i p) =
      (sphericalChartRadialDifferential l d
        ((A.param i p).val, fderiv ℝ (fun q : Vec l => ((A.param i) q).val) p)).rangeᗮ := by
  rw [range_sphericalChartRadialDifferential, sphericalNormalFiber, Submodule.span_insert,
    ← linkTangentFiber, A.linkTangentFiber_eq_range_chartDerivative hp]

end

end Schauder.Analyticity
