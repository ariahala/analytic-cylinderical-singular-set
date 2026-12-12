import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMeanCurvatureJets
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphMetricVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyProjectedHessianVariation
import Schauder.Geometry.Link.Jacobi.LinkJacobiProjectionFormula

/-! First variation of the fixed-projected mean curvature of the normalized graph jet. -/

namespace Schauder.Analyticity

open scoped BigOperators InnerProductSpace Matrix

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 600000 in
/-- The first variation consists of the projected ambient Hessian trace,
the spherical radial term, and the inverse-metric variation contracted
with the spherical second fundamental form. -/
theorem hasDerivAt_projectedNormalGraphCurvatureOfJet_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) :
    let x := A.param i
    let U (q : Vec l) := (u.val (x q)).val
    let X (t : ℝ) := linkNormalGraphChart A (t • u.val) i
    let P := (sphericalNormalFiber Γ (x p.val)).starProjection
    let H := (linkChartMetric x p.val)⁻¹
    let Dg : Matrix (Fin l) (Fin l) ℝ :=
      fun a b => -2 * ⟪U p.val, linkSecondFormCoord A i p a b⟫_ℝ
    HasDerivAt (fun t => P (sphericalChartMeanCurvatureOfJet (sphericalChartTwoJet (X t) p.val)))
      (P (A.ambientHessianTrace i U p.val) + (l : ℝ) • U p.val +
        ∑ a : Fin l, ∑ b : Fin l, (-(H * Dg * H)) a b • linkSecondFormCoord A i p a b) 0 := by
  intro x U X P H Dg
  let g := linkChartMetric x p.val
  let G (t : ℝ) := linkChartMetric (X t) p.val
  let Q (t : ℝ) := sphericalChartNormalProjection (X t p.val).val
    (fderiv ℝ (fun q => (X t q).val) p.val)
  let B (a b : Fin l) := linkSecondFormCoord A i p a b
  let T (a b : Fin l) := chartPartial a (chartPartial b U) p.val -
    ∑ j : Fin l, linkChristoffel x p.val a b j • chartPartial j U p.val
  let S (a b : Fin l) (t : ℝ) := P (Q t (chartPartial a (linkChartVector (X t) b) p.val))
  have hbase : (fun q => (X 0 q).val) = fun q => (x q).val := by
    funext q
    change linkDirection (0 • u.val) (x q) = (x q).val
    rw [zero_smul]
    simp [linkDirection, hsphere (x q)]
  have hG₀ : G 0 = g := by
    ext a b
    change ⟪chartPartial a (fun q => (X 0 q).val) p.val,
      chartPartial b (fun q => (X 0 q).val) p.val⟫_ℝ =
      ⟪chartPartial a (fun q => (x q).val) p.val, chartPartial b (fun q => (x q).val) p.val⟫_ℝ
    rw [hbase]
  have hQ₀ : Q 0 = P := by
    change sphericalChartNormalProjection (X 0 p.val).val
      (fderiv ℝ (fun q => (X 0 q).val) p.val) = P
    rw [congrFun hbase p.val, hbase, sphericalChartNormalProjection]
    exact congrArg (fun N : Submodule ℝ (Vec d) => N.starProjection)
      (sphericalNormalFiber_eq_orthogonal_radialChartDerivative A p.property).symm
  have hPP (z : Vec d) : P (P z) = P z :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  have hPU : P (U p.val) = U p.val :=
    Submodule.starProjection_eq_self_iff.mpr (u.val (x p.val)).property
  have hS₀ (a b : Fin l) : S a b 0 = B a b := by
    change P (Q 0 (chartPartial a (chartPartial b (fun q => (X 0 q).val)) p.val)) =
      P (chartPartial a (chartPartial b (fun q => (x q).val)) p.val)
    rw [hQ₀, hbase, hPP]
  have hS (a b : Fin l) : HasDerivAt (S a b) (P (T a b + g a b • U p.val)) 0 := by
    have h := hasDerivAt_fixedProjectedNormalGraphHessian_zero A hsphere u i p.property a b
    change HasDerivAt (S a b)
      (P (chartPartial a (chartPartial b U) p.val + g a b • U p.val -
        ∑ j : Fin l, linkChristoffel x p.val a b j • chartPartial j U p.val)) 0 at h
    simpa only [T, add_sub_right_comm] using h
  have hTerm (a b : Fin l) : HasDerivAt (fun t => (G t)⁻¹ a b • S a b t)
      (H a b • P (T a b + g a b • U p.val) + (-(H * Dg * H)) a b • B a b) 0 := by
    have hG : HasDerivAt (fun t => (G t)⁻¹ a b) ((-(H * Dg * H)) a b) 0 :=
      hasDerivAt_linkNormalGraphChart_inverseMetric_zero A hsphere u i p.property a b
    have h := hG.smul (hS a b)
    change HasDerivAt (fun t => (G t)⁻¹ a b • S a b t)
      ((G 0)⁻¹ a b • P (T a b + g a b • U p.val) + (-(H * Dg * H)) a b • S a b 0) 0 at h
    rwa [hG₀, hS₀] at h
  have hCurve : (fun t => P (sphericalChartMeanCurvatureOfJet (sphericalChartTwoJet (X t) p.val))) =
      fun t => ∑ a : Fin l, ∑ b : Fin l, (G t)⁻¹ a b • S a b t := by
    funext t
    change P (∑ a : Fin l, ∑ b : Fin l, (G t)⁻¹ a b •
      Q t (chartPartial a (linkChartVector (X t) b) p.val)) = _
    simp only [map_sum, map_smul, S]
  have hPTrace : P (A.ambientHessianTrace i U p.val) =
      ∑ a : Fin l, ∑ b : Fin l, P (H a b • T a b) := by
    let f (ab : Fin l × Fin l) := P (H ab.1 ab.2 • T ab.1 ab.2)
    unfold LinkAtlas.ambientHessianTrace
    rw [map_sum]
    change (∑ I : Fin 2 → Fin l, f (I 0, I 1)) = _
    exact (Fintype.sum_equiv (finTwoArrowEquiv (Fin l)).symm f
      (fun I => f (I 0, I 1)) (fun ⟨a, b⟩ => rfl)).symm.trans (Fintype.sum_prod_type f)
  have hRad : (∑ a : Fin l, ∑ b : Fin l, (H a b * g a b) • U p.val) = (l : ℝ) • U p.val := by
    have hsymm (a b : Fin l) : g a b = g b a := real_inner_comm _ _
    have hinv : H * g = 1 :=
      Matrix.nonsing_inv_mul g (A.posDef_chartMetric p.property).det_pos.ne'.isUnit
    have hcoeff : (∑ a : Fin l, ∑ b : Fin l, H a b * g a b) = (l : ℝ) := by
      calc
        _ = ∑ a : Fin l, (H * g) a a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun b _ => by rw [hsymm a b]
        _ = _ := by rw [hinv]; simp
    simp only [← Finset.sum_smul, hcoeff]
  have hSplit (a b : Fin l) : H a b • P (T a b + g a b • U p.val) =
      P (H a b • T a b) + (H a b * g a b) • U p.val := by
    simp only [map_add, map_smul, hPU, smul_add, smul_smul]
  have hsum := HasDerivAt.fun_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin l))) =>
    HasDerivAt.fun_sum fun b (_ : b ∈ (Finset.univ : Finset (Fin l))) => hTerm a b
  simp_rw [hSplit, Finset.sum_add_distrib] at hsum
  rw [← hPTrace, hRad] at hsum
  rw [hCurve]
  exact hsum

end

end Schauder.Analyticity
