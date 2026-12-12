import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyJacobiMetricContraction
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalProjectionDerivative
import Schauder.Geometry.Link.Jacobi.LinkJacobiProjectionFormula

/-!
# The ambient Hessian trace and the normal connection Laplacian

On normal values, the two derivatives of the normal projection contribute
exactly the second fundamental form potential after contracting with the
inverse chart metric.
-/

namespace Schauder

open scoped BigOperators InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem sum_inner_chart_normalProjection_deriv_eq_frame (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (p : (A.param i).source)
    (u w : sphericalNormalFiber Γ (A.param i p.val)) :
    let x := A.param i
    let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
    let D (a : Fin l) := fderiv ℝ P p.val (EuclideanSpace.single a 1)
    (∑ I : Fin 2 → Fin l, (linkChartMetric x p.val)⁻¹ (I 0) (I 1) *
      ⟪D (I 1) u.val, D (I 0) w.val⟫_ℝ) =
      ∑ α : Fin d, ∑ β : Fin d,
        ⟪linkSecondFormFrame A i p α β, u.val⟫_ℝ *
          ⟪linkSecondFormFrame A i p α β, w.val⟫_ℝ := by
  intro x P D
  let G := linkChartMetric x p.val
  let H := G⁻¹
  let X (k : Fin l) := linkChartVector x k p.val
  let K (v : Vec d) : Matrix (Fin l) (Fin l) ℝ :=
    fun a b => ⟪linkSecondFormCoord A i p a b, v⟫_ℝ
  have hP : DifferentiableAt ℝ P p.val :=
    (A.contDiffAt_sphericalNormalProjection hsphere p.property 1).differentiableAt (by norm_num)
  have hShape (a : Fin l) (v : sphericalNormalFiber Γ (x p.val)) :
      D a v.val = -(∑ c : Fin l, ∑ k : Fin l, (H c k * K v.val a c) • X k) := by
    have hDerivative : chartPartial a (fun q => P q v.val) p.val = D a v.val :=
      congrArg (fun L : Vec l →L[ℝ] Vec d => L (EuclideanSpace.single a 1))
        ((ContinuousLinearMap.apply ℝ (Vec d) v.val).fderiv_comp_left hP)
    rw [← hDerivative]
    exact A.chartPartial_normalProjection_apply_normal hsphere p.property a v
  have hInv : H * G = 1 :=
    Matrix.nonsing_inv_mul G (A.posDef_chartMetric p.property).det_pos.ne'.isUnit
  have hPair (a k : Fin l) (v : sphericalNormalFiber Γ (x p.val)) :
      ⟪X k, D a v.val⟫_ℝ = -K v.val a k := by
    rw [hShape a v, inner_neg_right]
    apply congrArg Neg.neg
    have hMetric (j : Fin l) : ⟪X k, X j⟫_ℝ = G j k := real_inner_comm _ _
    simp only [inner_sum, real_inner_smul_right, hMetric]
    calc
      _ = ∑ c : Fin l, K v.val a c * (H * G) c k := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [hInv]
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
  calc
    _ = ∑ ab : Fin l × Fin l, H ab.1 ab.2 * ⟪D ab.2 u.val, D ab.1 w.val⟫_ℝ := by
      apply Fintype.sum_equiv (finTwoArrowEquiv (Fin l))
      intro I
      rfl
    _ = ∑ a : Fin l, ∑ b : Fin l, H a b * ⟪D b u.val, D a w.val⟫_ℝ :=
      Fintype.sum_prod_type _
    _ = ∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, ∑ k : Fin l,
          H a b * ((H c k * K u.val b c) * K w.val a k) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hShape b u, inner_neg_left]
      simp only [sum_inner, real_inner_smul_left, hPair, mul_neg, Finset.sum_neg_distrib,
        neg_neg, Finset.mul_sum]
    _ = ∑ a : Fin l, ∑ k : Fin l, ∑ b : Fin l, ∑ c : Fin l,
          H a b * ((H c k * K u.val b c) * K w.val a k) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      calc
        _ = ∑ b : Fin l, ∑ k : Fin l, ∑ c : Fin l,
              H a b * ((H c k * K u.val b c) * K w.val a k) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = ∑ a : Fin l, ∑ k : Fin l, (H * K u.val * H) a k * K w.val a k := by
      rw [mul_assoc H (K u.val) H]
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := Analyticity.sum_inverseMetric_mul_secondForm_eq_frame A i p u.val w.val

/-- Pairing the normal connection Laplacian with a normal vector equals the
ambient Hessian trace pairing plus the second fundamental form potential. -/
theorem LinkAtlas.inner_linkNormalLaplacianAt_eq_ambientHessianTrace_add_potential
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) (w : sphericalNormalFiber Γ (A.param i p.val)) :
    let U (q : Vec l) := (u.val (A.param i q)).val
    ⟪linkNormalLaplacianAt A u i p, w.val⟫_ℝ =
      ⟪A.ambientHessianTrace i U p.val, w.val⟫_ℝ +
        ∑ α : Fin d, ∑ β : Fin d,
          ⟪linkSecondFormFrame A i p α β, U p.val⟫_ℝ *
            ⟪linkSecondFormFrame A i p α β, w.val⟫_ℝ := by
  intro U
  rw [← sum_inner_chart_normalProjection_deriv_eq_frame A hsphere i p (u.val (A.param i p.val)) w,
    A.linkNormalLaplacianAt_trace]
  have hJet (I : Fin 2 → Fin l) := A.inner_linkChartJet_two_eq hsphere u p.property I w
  simp only [sum_inner, real_inner_smul_left, hJet, mul_add, Finset.sum_add_distrib,
    LinkAtlas.ambientHessianTrace, U]

end Schauder
