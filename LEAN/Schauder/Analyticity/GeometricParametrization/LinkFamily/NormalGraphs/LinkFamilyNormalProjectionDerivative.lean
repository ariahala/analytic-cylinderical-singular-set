import Schauder.Geometry.Link.Jacobi.LinkTranslationCoefficients
import Schauder.Geometry.Link.Jets.LinkProjectedDerivative

/-!
# Spatial derivative of the spherical normal projector on a normal vector

In a link chart, the derivative of the normal projection on a normal vector
is the negative of the corresponding shape operator. This is the first-jet
identity used when comparing the ambient Hessian trace to the normal connection
Laplacian in the mean-curvature linearization.
-/

namespace Schauder

open scoped ContDiff InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Holding the normal input fixed, the chart derivative of the spherical
normal projection is expressed in the tangent frame using the inverse metric. -/
theorem LinkAtlas.chartPartial_normalProjection_apply_normal (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (a : Fin l) (u : sphericalNormalFiber Γ (A.param i p)) :
    let x := A.param i
    let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
    chartPartial a (fun q => P q u.val) p =
      -(∑ b : Fin l, ∑ c : Fin l,
        ((linkChartMetric x p)⁻¹ b c * ⟪linkSecondFormCoordChart x a b p, u.val⟫_ℝ) •
          linkChartVector x c p) := by
  intro x P
  let e : Vec l := EuclideanSpace.single a 1
  have hP : DifferentiableAt ℝ P p :=
    (A.contDiffAt_sphericalNormalProjection hsphere hp 1).differentiableAt (by norm_num)
  have hDerivative (v : Vec d) : chartPartial a (fun q => P q v) p = fderiv ℝ P p e v :=
    congrArg (fun L : Vec l →L[ℝ] Vec d => L e)
      ((ContinuousLinearMap.apply ℝ (Vec d) v).fderiv_comp_left hP)
  have hSymm (q : Vec l) (v w : Vec d) : ⟪P q v, w⟫_ℝ = ⟪v, P q w⟫_ℝ :=
    (sphericalNormalFiber Γ (x q)).inner_starProjection_left_eq_right v w
  have hFix : P p u.val = u.val := Submodule.starProjection_eq_self_iff.mpr u.property
  apply ext_inner_right ℝ
  intro v
  have hProjected : P p (chartPartial a (fun q => P q v) p) =
      -(∑ b : Fin l, linkTangentCoeff x p v b • linkSecondFormCoordChart x a b p) :=
    A.normalProjection_chartPartial_translation hsphere hp v a
  calc
    _ = ⟪u.val, chartPartial a (fun q => P q v) p⟫_ℝ := by
      rw [hDerivative u.val, hDerivative v]
      exact inner_fderiv_projection_symm hP hSymm e u.val v
    _ = ⟪u.val, P p (chartPartial a (fun q => P q v) p)⟫_ℝ := by
      simpa only [hFix] using hSymm p u.val (chartPartial a (fun q => P q v) p)
    _ = _ := by
      rw [hProjected]
      simp only [inner_neg_right, inner_neg_left, inner_sum, sum_inner, real_inner_smul_right,
        real_inner_smul_left, linkTangentCoeff, real_inner_comm u.val, Finset.sum_mul]
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      exact mul_right_comm _ _ _

end Schauder
