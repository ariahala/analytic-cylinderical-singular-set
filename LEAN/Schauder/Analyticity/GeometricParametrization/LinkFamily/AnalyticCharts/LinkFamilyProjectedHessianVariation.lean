import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartNormalProjectionVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation
import Schauder.Geometry.Link.Jacobi.LinkTranslationCodazzi

/-!
# First variation of the fixed-projected chart Hessian

The angular Hessian splits into its spherical second form, radial part,
and Christoffel contribution. Varying the normal projector gives the
radial and connection corrections without differentiating Christoffel
coefficients.
-/

namespace Schauder.Analyticity

open scoped BigOperators

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)}

/-- The first variation of an ambient chart Hessian entry, projected to the
moving spherical normal space and then to the original normal space. -/
theorem hasDerivAt_fixedProjectedNormalGraphHessian_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) (a b : Fin l) :
    let x := A.param i
    let U (q : Vec l) := (u.val (x q)).val
    let X (t : ℝ) := linkNormalGraphChart A (t • u.val) i
    let P := (sphericalNormalFiber Γ (x p)).starProjection
    HasDerivAt (fun t => P (sphericalChartNormalProjection (X t p).val
        (fderiv ℝ (fun q => (X t q).val) p) (chartPartial a (linkChartVector (X t) b) p)))
      (P (chartPartial a (chartPartial b U) p + linkChartMetric x p a b • U p -
        ∑ j : Fin l, linkChristoffel x p a b j • chartPartial j U p)) 0 := by
  intro x U X P
  let θ (t : ℝ) := (X t p).val
  let D (t : ℝ) := fderiv ℝ (fun q => (X t q).val) p
  let H (t : ℝ) := chartPartial a (linkChartVector (X t) b) p
  let Q (t : ℝ) := sphericalChartNormalProjection (θ t) (D t)
  have hbase : (fun q => (X 0 q).val) = fun q => (x q).val := by
    funext q
    change linkDirection (0 • u.val) (x q) = (x q).val
    rw [zero_smul]
    simp [linkDirection, hsphere (x q)]
  have hθ₀ : θ 0 = (x p).val := congrFun hbase p
  have hD₀ : D 0 = fderiv ℝ (fun q => (x q).val) p := by simp only [D, hbase]
  have hH₀ : H 0 = chartPartial a (linkChartVector x b) p := by
    change chartPartial a (chartPartial b (fun q => (X 0 q).val)) p =
      chartPartial a (chartPartial b (fun q => (x q).val)) p
    rw [hbase]
  have hθ : HasDerivAt θ (U p) 0 := hasDerivAt_linkDirection_smul_zero u.val (x p) (hsphere (x p))
  have hD : HasDerivAt D (fderiv ℝ U p) 0 :=
    hasDerivAt_linkNormalGraphChart_fderiv_zero A hsphere u i hp
  have hH : HasDerivAt H (chartPartial a (chartPartial b U) p) 0 :=
    hasDerivAt_linkNormalGraphChart_hessian_zero A hsphere u i hp a b
  have hQ : DifferentiableAt ℝ Q 0 := by
    apply differentiableAt_sphericalChartNormalProjection_curve hθ.differentiableAt hD.differentiableAt
    · rw [hθ₀]
      exact hsphere (x p)
    · rw [hD₀]
      exact A.regular_param i p hp
    · rw [hθ₀, hD₀]
      exact A.inner_chartDerivative_radial_eq_zero hsphere hp
  have hQP : Q 0 = P := by
    change sphericalChartNormalProjection (θ 0) (D 0) = P
    rw [hθ₀, hD₀, sphericalChartNormalProjection]
    exact congrArg (fun N : Submodule ℝ (Vec d) => N.starProjection)
      (sphericalNormalFiber_eq_orthogonal_radialChartDerivative A hp).symm
  have hPP (z : Vec d) : P (P z) = P z :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  let B := linkSecondFormCoordChart x a b p
  let g := linkChartMetric x p a b
  let w : Vec l := ∑ j : Fin l, linkChristoffel x p a b j • EuclideanSpace.single j 1
  have hw : D 0 w = ∑ j : Fin l, linkChristoffel x p a b j • linkChartVector x j p := by
    rw [hD₀]
    simp only [w, map_sum, map_smul, linkChartVector, chartPartial]
  have hUw : fderiv ℝ U p w = ∑ j : Fin l, linkChristoffel x p a b j • chartPartial j U p := by
    simp only [w, map_sum, map_smul, chartPartial]
  have hsplit : H 0 = B + ((-g) • θ 0 + D 0 w) := by
    rw [hH₀, hθ₀, hw, A.chartPartial_linkChartVector_eq hsphere hp a b, add_assoc]
  have hB : Q 0 B = B := by
    rw [hQP]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  have hQB : P (deriv Q 0 B) = 0 := by
    rw [← hQP]
    exact sphericalChartNormalProjection_deriv_apply_of_fixed hQ hB
  have hQH : P (deriv Q 0 (H 0)) = -P ((-g) • U p + fderiv ℝ U p w) := by
    have hRT := deriv_sphericalChartNormalProjection_apply_radial_add_tangent hθ hD hQ (-g) w
    change deriv Q 0 ((-g) • θ 0 + D 0 w) = -Q 0 ((-g) • U p + fderiv ℝ U p w) at hRT
    rw [hsplit, map_add, map_add, hQB, zero_add, hRT, hQP, map_neg, hPP]
  have h := P.hasFDerivAt.comp_hasDerivAt 0 (hQ.hasDerivAt.clm_apply hH)
  change HasDerivAt (fun t => P (Q t (H t)))
    (P (deriv Q 0 (H 0) + Q 0 (chartPartial a (chartPartial b U) p))) 0 at h
  rw [map_add, hQH, hQP, hPP, hUw] at h
  have heq : -P ((-g) • U p + ∑ j : Fin l, linkChristoffel x p a b j • chartPartial j U p) +
      P (chartPartial a (chartPartial b U) p) =
      P (chartPartial a (chartPartial b U) p + g • U p -
        ∑ j : Fin l, linkChristoffel x p a b j • chartPartial j U p) := by
    rw [map_add, map_sub, map_add, neg_smul, map_neg]
    abel
  rwa [heq] at h

end

end Schauder.Analyticity
