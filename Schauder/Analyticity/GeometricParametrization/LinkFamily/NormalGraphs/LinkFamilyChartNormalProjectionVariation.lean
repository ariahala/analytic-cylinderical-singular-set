import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartNormalProjection
import Schauder.Geometry.Link.Jets.LinkProjectedDerivative

/-!
# First variation of a spherical chart normal projection

The derivative on the radial and chart tangent directions follows by
differentiating their annihilation by the moving projection. The normal
component of the derivative on a normal input vanishes by idempotence.
-/

namespace Schauder.Analyticity

open scoped InnerProductSpace

noncomputable section

variable {l d : ℕ}

/-- Orthogonal projection away from the radial and chart tangent directions. -/
def sphericalChartNormalProjection (θ : Vec d) (D : Vec l →L[ℝ] Vec d) : Vec d →L[ℝ] Vec d :=
  (sphericalChartRadialDifferential l d (θ, D)).rangeᗮ.starProjection

/-- The chart's normal projector annihilates each radial-tangent combination. -/
theorem sphericalChartNormalProjection_apply_radial_add_tangent
    (θ : Vec d) (D : Vec l →L[ℝ] Vec d) (s : ℝ) (w : Vec l) :
    sphericalChartNormalProjection θ D (s • θ + D w) = 0 := by
  apply Submodule.starProjection_orthogonal_apply_eq_zero
  exact ⟨WithLp.toLp 2 (s, w), rfl⟩

/-- Along a differentiable chart deformation, the moving normal projector is
differentiable at a regular spherical base chart. -/
theorem differentiableAt_sphericalChartNormalProjection_curve
    {θ : ℝ → Vec d} {D : ℝ → Vec l →L[ℝ] Vec d} {t₀ : ℝ}
    (hθ : DifferentiableAt ℝ θ t₀) (hD : DifferentiableAt ℝ D t₀)
    (hunit : ‖θ t₀‖ = 1) (hinj : Function.Injective (D t₀))
    (horth : ∀ w, ⟪θ t₀, D t₀ w⟫_ℝ = 0) :
    DifferentiableAt ℝ (fun t => sphericalChartNormalProjection (θ t) (D t)) t₀ := by
  have h : DifferentiableAt ℝ (fun z : Vec d × (Vec l →L[ℝ] Vec d) =>
      sphericalChartNormalProjection z.1 z.2) (θ t₀, D t₀) :=
    (analyticAt_sphericalChartNormalProjection (θ t₀) (D t₀) hunit hinj horth).differentiableAt
  exact h.comp t₀ (hθ.prodMk hD)

/-- The derivative of the moving projector applied to a base radial-tangent
vector is the negative normal projection of that vector's velocity. -/
theorem deriv_sphericalChartNormalProjection_apply_radial_add_tangent
    {θ : ℝ → Vec d} {D : ℝ → Vec l →L[ℝ] Vec d} {t₀ : ℝ}
    {θ' : Vec d} {D' : Vec l →L[ℝ] Vec d}
    (hθ : HasDerivAt θ θ' t₀) (hD : HasDerivAt D D' t₀)
    (hQ : DifferentiableAt ℝ (fun t => sphericalChartNormalProjection (θ t) (D t)) t₀)
    (s : ℝ) (w : Vec l) :
    deriv (fun t => sphericalChartNormalProjection (θ t) (D t)) t₀ (s • θ t₀ + D t₀ w) =
      -sphericalChartNormalProjection (θ t₀) (D t₀) (s • θ' + D' w) := by
  let e := ContinuousLinearMap.apply ℝ (Vec d) w
  have hw : HasDerivAt (fun t => D t w) (D' w) t₀ :=
    e.hasFDerivAt.comp_hasDerivAt t₀ hD
  have h := hQ.hasDerivAt.clm_apply ((hθ.const_smul s).add hw)
  change HasDerivAt (fun t => sphericalChartNormalProjection (θ t) (D t)
    (s • θ t + D t w)) _ t₀ at h
  have hz : (fun t => sphericalChartNormalProjection (θ t) (D t) (s • θ t + D t w)) =
      fun _ => 0 :=
    funext fun t => sphericalChartNormalProjection_apply_radial_add_tangent (θ t) (D t) s w
  rw [hz] at h
  exact eq_neg_of_add_eq_zero_left (h.unique (hasDerivAt_const t₀ (0 : Vec d)))

/-- The normally projected derivative on a fixed vector in the base normal
fiber vanishes. -/
theorem sphericalChartNormalProjection_deriv_apply_of_fixed
    {θ : ℝ → Vec d} {D : ℝ → Vec l →L[ℝ] Vec d} {t₀ : ℝ} {w : Vec d}
    (hQ : DifferentiableAt ℝ (fun t => sphericalChartNormalProjection (θ t) (D t)) t₀)
    (hw : sphericalChartNormalProjection (θ t₀) (D t₀) w = w) :
    sphericalChartNormalProjection (θ t₀) (D t₀)
      (deriv (fun t => sphericalChartNormalProjection (θ t) (D t)) t₀ w) = 0 := by
  have h := fderiv_projection_image_to_kernel hQ (fun t z =>
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ z)) 1 hw
  simpa only [deriv] using h

end

end Schauder.Analyticity
