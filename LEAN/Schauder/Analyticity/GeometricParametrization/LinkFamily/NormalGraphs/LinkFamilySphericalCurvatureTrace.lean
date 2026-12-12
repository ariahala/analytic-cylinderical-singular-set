import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyProjectedMeanCurvature
import Schauder.Geometry.Link.Jacobi.LinkJacobiProjectionFormula

namespace Schauder.Analyticity

open scoped BigOperators InnerProductSpace Matrix

variable {d l : ℕ} {Γ : Set (Vec d)}

/-- The unnormalized spherical mean curvature is the ambient covariant trace of the
chart position plus the dimension times the position. -/
theorem sphericalChartMeanCurvature_eq_ambientHessianTrace_add_radial
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    (sphericalChartMeanCurvature (A.param i) p).val =
      A.ambientHessianTrace i (fun q => ((A.param i) q).val) p +
        (l : ℝ) • ((A.param i) p).val := by
  let x := A.param i
  let θ := (x p).val
  let g := linkChartMetric x p
  let H := g⁻¹
  let f (ab : Fin l × Fin l) : Vec d :=
    H ab.1 ab.2 • (chartPartial ab.1 (linkChartVector x ab.2) p -
      ∑ j : Fin l, linkChristoffel x p ab.1 ab.2 j • linkChartVector x j p)
  have htrace : A.ambientHessianTrace i (fun q => ((A.param i) q).val) p =
      ∑ a : Fin l, ∑ b : Fin l, f (a, b) := by
    change (∑ I : Fin 2 → Fin l, f (I 0, I 1)) = _
    exact (Fintype.sum_equiv (finTwoArrowEquiv (Fin l)).symm f
      (fun I => f (I 0, I 1)) (fun ⟨a, b⟩ => rfl)).symm.trans (Fintype.sum_prod_type f)
  have hcoeff : (∑ a : Fin l, ∑ b : Fin l, H a b * g a b) = (l : ℝ) := by
    have hsymm (a b : Fin l) : g a b = g b a := real_inner_comm _ _
    have hinv : H * g = 1 :=
      Matrix.nonsing_inv_mul g (A.posDef_chartMetric hp).det_pos.ne'.isUnit
    calc
      _ = ∑ a : Fin l, (H * g) a a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun b _ => by rw [hsymm a b]
      _ = _ := by rw [hinv]; simp
  have hF (a b : Fin l) : f (a, b) =
      H a b • linkSecondFormCoordChart x a b p - (H a b * g a b) • θ := by
    change H a b • (chartPartial a (linkChartVector x b) p -
      ∑ j : Fin l, linkChristoffel x p a b j • linkChartVector x j p) = _
    rw [A.chartPartial_linkChartVector_eq hsphere hp a b]
    change H a b • ((linkSecondFormCoordChart x a b p + (-g a b) • θ + _) - _) = _
    rw [add_sub_cancel_right, neg_smul, ← sub_eq_add_neg, smul_sub, smul_smul]
  have hrad : (∑ a : Fin l, ∑ b : Fin l, (H a b * g a b) • θ) = (l : ℝ) • θ := by
    calc
      _ = (∑ a : Fin l, ∑ b : Fin l, H a b * g a b) • θ := by
        simp only [Finset.sum_smul]
      _ = _ := by rw [hcoeff]
  rw [coe_sphericalChartMeanCurvature, htrace]
  change (∑ a : Fin l, ∑ b : Fin l, H a b • linkSecondFormCoordChart x a b p) =
    (∑ a : Fin l, ∑ b : Fin l, f (a, b)) + (l : ℝ) • θ
  simp_rw [hF, Finset.sum_sub_distrib]
  rw [hrad, sub_add_cancel]

end Schauder.Analyticity
