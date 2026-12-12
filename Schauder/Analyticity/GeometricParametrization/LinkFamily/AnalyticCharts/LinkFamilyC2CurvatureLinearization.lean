import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyC2NormalGraphVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartNormalProjectionVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyInverseMetricVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyJacobiPotentialVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMeanCurvatureJets
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyShiftedJacobiLinearization
import Schauder.Geometry.Link.Jacobi.LinkTranslationCodazzi

/-!
# Local linearization of the projected curvature along a C² height

The pointwise linearization uses two spatial chart derivatives.
Its value is the fixed-projected ambient Hessian
trace, twice the second fundamental form potential, and the spherical shift.
-/

namespace Schauder.Analyticity

open Filter
open scoped BigOperators InnerProductSpace Matrix Topology

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)}

/-- Local two-jet formula for the shifted Jacobi value on a normal height. -/
def projectedNormalGraphCurvatureLinearizationOfJet (A : LinkAtlas l Γ) (u : NormalSection Γ)
    (i : Fin A.count) (p : (A.param i).source) : Vec d :=
  let U (q : Vec l) := (u (A.param i q)).val
  let P := (sphericalNormalFiber Γ (A.param i p.val)).starProjection
  P (A.ambientHessianTrace i U p.val) +
    (2 : ℝ) • (∑ a : Fin d, ∑ b : Fin d,
      ⟪linkSecondFormFrame A i p a b, U p.val⟫_ℝ • linkSecondFormFrame A i p a b) +
    (l : ℝ) • U p.val

private theorem inner_chartPartial_normal_chartVector (A : LinkAtlas l Γ) (u : NormalSection Γ)
    (i : Fin A.count) (p : (A.param i).source)
    (hU : DifferentiableAt ℝ (fun q => (u (A.param i q)).val) p.val) (a b : Fin l) :
    let x := A.param i
    let U (q : Vec l) := (u (x q)).val
    ⟪chartPartial a U p.val, linkChartVector x b p.val⟫_ℝ =
      -⟪U p.val, linkSecondFormCoordChart x a b p.val⟫_ℝ := by
  intro x U
  let V := linkChartVector x b
  have hV : DifferentiableAt ℝ V p.val :=
    (A.contDiffAt_linkChartVector p.property 1 b).differentiableAt (by norm_num)
  have hOrth : (fun q => ⟪U q, V q⟫_ℝ) =ᶠ[𝓝 p.val] fun _ => 0 := by
    filter_upwards [(A.param i).open_source.mem_nhds p.property] with q hq
    let N := sphericalNormalFiber Γ (x q)
    have hFix : N.starProjection (U q) = U q :=
      Submodule.starProjection_eq_self_iff.mpr (u (x q)).property
    have hPV : N.starProjection (V q) = 0 := A.sphericalNormalProjection_linkChartVector hq b
    rw [← hFix, N.inner_starProjection_left_eq_right, hPV, inner_zero_right]
  have hd := congrArg (fun L : Vec l →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) hOrth.fderiv_eq
  change fderiv ℝ (fun q => ⟪U q, V q⟫_ℝ) p.val (EuclideanSpace.single a 1) =
    fderiv ℝ (fun _ : Vec l => (0 : ℝ)) p.val (EuclideanSpace.single a 1) at hd
  have hEval := fderiv_inner_apply ℝ (f := U) (g := V) hU hV (EuclideanSpace.single a 1)
  rw [hEval, (hasFDerivAt_const (x := p.val) (0 : ℝ)).fderiv, zero_apply] at hd
  change ⟪U p.val, chartPartial a V p.val⟫_ℝ + ⟪chartPartial a U p.val, V p.val⟫_ℝ = 0 at hd
  let N := sphericalNormalFiber Γ (x p.val)
  have hFix : N.starProjection (U p.val) = U p.val :=
    Submodule.starProjection_eq_self_iff.mpr (u (x p.val)).property
  have hz : ⟪U p.val, chartPartial a V p.val⟫_ℝ =
      ⟪U p.val, linkSecondFormCoordChart x a b p.val⟫_ℝ := by
    have h := N.inner_starProjection_left_eq_right (U p.val) (chartPartial a V p.val)
    rwa [hFix] at h
  rw [hz, add_comm] at hd
  exact eq_neg_of_add_eq_zero_left hd

set_option maxHeartbeats 800000 in
/-- The pointwise first variation of projected curvature along a normal
height that is twice continuously differentiable in the given chart. -/
theorem hasDerivAt_projectedNormalGraphCurvatureOfJet_of_contDiffAt (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : NormalSection Γ)
    (i : Fin A.count) (p : (A.param i).source)
    (hU : ContDiffAt ℝ 2 (fun q => (u (A.param i q)).val) p.val) :
    let P := (sphericalNormalFiber Γ (A.param i p.val)).starProjection
    HasDerivAt (fun t : ℝ => P (sphericalChartMeanCurvatureOfJet
      (sphericalChartTwoJet (linkNormalGraphChart A (t • u) i) p.val)))
      (projectedNormalGraphCurvatureLinearizationOfJet A u i p) 0 := by
  intro P
  let x := A.param i
  let U (q : Vec l) := (u (x q)).val
  let X (t : ℝ) := linkNormalGraphChart A (t • u) i
  let θ (t : ℝ) := (X t p.val).val
  let D (t : ℝ) := fderiv ℝ (fun q => (X t q).val) p.val
  let E (a b : Fin l) (t : ℝ) := chartPartial a (linkChartVector (X t) b) p.val
  let B (a b : Fin l) := linkSecondFormCoord A i p a b
  let g := linkChartMetric x p.val
  let H := g⁻¹
  let G (t : ℝ) := linkChartMetric (X t) p.val
  let Dg : Matrix (Fin l) (Fin l) ℝ := fun a b => -2 * ⟪U p.val, B a b⟫_ℝ
  let Q (t : ℝ) := sphericalChartNormalProjection (θ t) (D t)
  let S (a b : Fin l) (t : ℝ) := P (Q t (E a b t))
  let T (a b : Fin l) := chartPartial a (chartPartial b U) p.val -
    ∑ j : Fin l, linkChristoffel x p.val a b j • chartPartial j U p.val
  have hbase : (fun q => (X 0 q).val) = fun q => (x q).val := by
    funext q
    change linkDirection (0 • u) (x q) = (x q).val
    rw [zero_smul]
    simp [linkDirection, hsphere (x q)]
  have hθ₀ : θ 0 = (x p.val).val := congrFun hbase p.val
  have hD₀ : D 0 = fderiv ℝ (fun q => (x q).val) p.val := by simp only [D, hbase]
  have hθ : HasDerivAt θ (U p.val) 0 := hasDerivAt_linkDirection_smul_zero u (x p.val) (hsphere _)
  obtain ⟨hD, hE⟩ := hasDerivAt_linkNormalGraphChart_spatialJets_of_contDiffAt A hsphere u i p hU
  change HasDerivAt D (fderiv ℝ U p.val) 0 at hD
  change ∀ a b, HasDerivAt (E a b) (chartPartial a (chartPartial b U) p.val) 0 at hE
  have hQ : DifferentiableAt ℝ Q 0 := by
    apply differentiableAt_sphericalChartNormalProjection_curve hθ.differentiableAt hD.differentiableAt
    · rw [hθ₀]
      exact hsphere (x p.val)
    · rw [hD₀]
      exact A.regular_param i p.val p.property
    · rw [hθ₀, hD₀]
      exact A.inner_chartDerivative_radial_eq_zero hsphere p.property
  have hQ₀ : Q 0 = P := by
    change sphericalChartNormalProjection (θ 0) (D 0) = P
    rw [hθ₀, hD₀, sphericalChartNormalProjection]
    exact congrArg (fun N : Submodule ℝ (Vec d) => N.starProjection)
      (sphericalNormalFiber_eq_orthogonal_radialChartDerivative A p.property).symm
  have hPP (z : Vec d) : P (P z) = P z :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  have hPU : P (U p.val) = U p.val :=
    Submodule.starProjection_eq_self_iff.mpr (u (x p.val)).property
  have hE₀ (a b : Fin l) : E a b 0 = chartPartial a (linkChartVector x b) p.val := by
    change chartPartial a (chartPartial b (fun q => (X 0 q).val)) p.val =
      chartPartial a (chartPartial b (fun q => (x q).val)) p.val
    rw [hbase]
  have hS₀ (a b : Fin l) : S a b 0 = B a b := by
    change P (Q 0 (E a b 0)) = P (chartPartial a (linkChartVector x b) p.val)
    rw [hQ₀, hE₀, hPP]
  have hS (a b : Fin l) : HasDerivAt (S a b) (P (T a b + g a b • U p.val)) 0 := by
    let w : Vec l := ∑ j : Fin l, linkChristoffel x p.val a b j • EuclideanSpace.single j 1
    have hw : D 0 w = ∑ j : Fin l, linkChristoffel x p.val a b j • linkChartVector x j p.val := by
      rw [hD₀]
      simp only [w, map_sum, map_smul, linkChartVector, chartPartial]
    have hUw : fderiv ℝ U p.val w = ∑ j : Fin l, linkChristoffel x p.val a b j • chartPartial j U p.val := by
      simp only [w, map_sum, map_smul, chartPartial]
    have hSplit : E a b 0 = B a b + ((-g a b) • θ 0 + D 0 w) := by
      change E a b 0 = linkSecondFormCoordChart x a b p.val + ((-g a b) • θ 0 + D 0 w)
      rw [hE₀, hθ₀, hw, A.chartPartial_linkChartVector_eq hsphere p.property a b, add_assoc]
    have hB : Q 0 (B a b) = B a b := by
      rw [hQ₀]
      exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    have hQB : P (deriv Q 0 (B a b)) = 0 := by
      rw [← hQ₀]
      exact sphericalChartNormalProjection_deriv_apply_of_fixed hQ hB
    have hQE : P (deriv Q 0 (E a b 0)) = -P ((-g a b) • U p.val + fderiv ℝ U p.val w) := by
      have h := deriv_sphericalChartNormalProjection_apply_radial_add_tangent hθ hD hQ (-g a b) w
      change deriv Q 0 ((-g a b) • θ 0 + D 0 w) = -Q 0 ((-g a b) • U p.val + fderiv ℝ U p.val w) at h
      rw [hSplit, map_add, map_add, hQB, zero_add, h, hQ₀, map_neg, hPP]
    have h := P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hQ.hasDerivAt.clm_apply (hE a b))
    change HasDerivAt (S a b)
      (P (deriv Q 0 (E a b 0) + Q 0 (chartPartial a (chartPartial b U) p.val))) 0 at h
    rw [map_add, hQE, hQ₀, hPP, hUw] at h
    convert h using 1
    simp only [T, map_add, map_sub, neg_smul, map_neg]
    abel
  have hVector₀ (a : Fin l) : linkChartVector (X 0) a p.val = linkChartVector x a p.val := by
    simp only [linkChartVector, hbase]
  have hG₀ : G 0 = g := by
    ext a b
    change ⟪linkChartVector (X 0) a p.val, linkChartVector (X 0) b p.val⟫_ℝ =
      ⟪linkChartVector x a p.val, linkChartVector x b p.val⟫_ℝ
    rw [hVector₀, hVector₀]
  have hMetric (a b : Fin l) : HasDerivAt (fun t => G t a b) (Dg a b) 0 := by
    have hVector (j : Fin l) : HasDerivAt (fun t => linkChartVector (X t) j p.val)
        (chartPartial j U p.val) 0 := by
      let eval : (Vec l →L[ℝ] Vec d) →L[ℝ] Vec d :=
        ContinuousLinearMap.apply ℝ (Vec d) (EuclideanSpace.single j (1 : ℝ))
      exact eval.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hD
    have h := HasDerivAt.inner ℝ (hVector a) (hVector b)
    have hpair := inner_chartPartial_normal_chartVector A u i p (hU.differentiableAt (by norm_num))
    have hsymm : linkSecondFormCoordChart x b a p.val = linkSecondFormCoordChart x a b p.val := by
      unfold linkSecondFormCoordChart
      rw [A.chartPartial_linkChartVector_symm p.property b a]
    rw [hVector₀ a, hVector₀ b, real_inner_comm (chartPartial b U p.val) (linkChartVector x a p.val),
      hpair b a, hpair a b, hsymm] at h
    change HasDerivAt (fun t => G t a b) _ 0 at h
    convert h using 1
    change -2 * ⟪U p.val, linkSecondFormCoordChart x a b p.val⟫_ℝ = _
    ring
  have hInv (a b : Fin l) : HasDerivAt (fun t => (G t)⁻¹ a b) ((-(H * Dg * H)) a b) 0 := by
    have hdet : (G 0).det ≠ 0 := by
      rw [hG₀]
      exact (A.posDef_chartMetric p.property).det_pos.ne'
    simpa only [hG₀] using hasDerivAt_inverseMatrix_apply_of_entries (M := G) (M' := Dg)
      hMetric hdet a b
  have hTerm (a b : Fin l) : HasDerivAt (fun t => (G t)⁻¹ a b • S a b t)
      (H a b • P (T a b + g a b • U p.val) + (-(H * Dg * H)) a b • B a b) 0 := by
    have h := (hInv a b).smul (hS a b)
    change HasDerivAt (fun t => (G t)⁻¹ a b • S a b t)
      ((G 0)⁻¹ a b • P (T a b + g a b • U p.val) + (-(H * Dg * H)) a b • S a b 0) 0 at h
    rwa [hG₀, hS₀] at h
  have hCurve : (fun t => P (sphericalChartMeanCurvatureOfJet (sphericalChartTwoJet (X t) p.val))) =
      fun t => ∑ a : Fin l, ∑ b : Fin l, (G t)⁻¹ a b • S a b t := by
    funext t
    change P (∑ a : Fin l, ∑ b : Fin l, (G t)⁻¹ a b • Q t (E a b t)) = _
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
    have hinv : H * g = 1 := Matrix.nonsing_inv_mul g (A.posDef_chartMetric p.property).det_pos.ne'.isUnit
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
  have hPotential : (∑ a : Fin l, ∑ b : Fin l, (-(H * Dg * H)) a b • B a b) =
      (2 : ℝ) • ∑ a : Fin d, ∑ b : Fin d,
        ⟪linkSecondFormFrame A i p a b, U p.val⟫_ℝ • linkSecondFormFrame A i p a b :=
    sum_inverseMetricVariation_smul_secondForm_eq_two_potential A i p (U p.val)
  rw [hPotential, add_right_comm] at hsum
  change HasDerivAt (fun t => P (sphericalChartMeanCurvatureOfJet (sphericalChartTwoJet (X t) p.val))) _ _
  rw [hCurve]
  exact hsum

/-- On smooth heights the two-jet formula agrees with the existing Jacobi
operator plus the spherical shift. -/
theorem projectedNormalGraphCurvatureLinearizationOfJet_eq_shiftedJacobi
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) :
    projectedNormalGraphCurvatureLinearizationOfJet A u.val i p =
      linkJacobiAt A u i p + (l : ℝ) • (u.val (A.param i p.val)).val := by
  have hU : ContDiffAt ℝ 2 (fun q => (u.val (A.param i q)).val) p.val :=
    (u.property i 2).contDiffAt ((A.param i).open_source.mem_nhds p.property)
  exact (hasDerivAt_projectedNormalGraphCurvatureOfJet_of_contDiffAt A hsphere u.val i p hU).unique
    (hasDerivAt_projectedNormalGraphCurvatureOfJet_eq_shiftedJacobi A hsphere u i p)

end

end Schauder.Analyticity
