import Schauder.Geometry.Link.Jets.LinkJetNormIdentity

/-! Coordinate contraction and potential symmetry for the link Jacobi operator. -/

namespace Schauder

open scoped InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The first chart jet applies the spherical normal projection to the
ambient derivative of a normal section. -/
theorem linkChartJet_one_eq (x : Vec l → Γ) (u : NormalSection Γ) (p : Vec l)
    (I : Fin 1 → Fin l) :
    linkChartJet x u 1 p I = (sphericalNormalFiber Γ (x p)).starProjection
      (chartPartial (I 0) (fun q => (u (x q)).val) p) := by
  simp only [linkChartJet, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
    Submodule.coe_orthogonalProjectionOnto_apply]

/-- The second chart jet differentiates the projected first derivative
and subtracts the Christoffel correction in its covariant slot. -/
theorem linkChartJet_two_eq (x : Vec l → Γ) (u : NormalSection Γ) (p : Vec l)
    (I : Fin 2 → Fin l) :
    let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
    let f (q : Vec l) := (u (x q)).val
    let D (a : Fin l) (q : Vec l) := P q (chartPartial a f q)
    linkChartJet x u 2 p I = P p (chartPartial (I 0) (D (I 1)) p) -
      ∑ a : Fin l, linkChristoffel x p (I 0) (I 1) a • D a p := by
  intro P f D
  rw [linkChartJet]
  simp only [linkChartJet_one_eq, Fin.sum_univ_one, Function.update_self]
  rfl

/-- In each chart, the connection Laplacian is the inverse-metric trace of
the second covariant derivative. -/
theorem LinkAtlas.linkNormalLaplacianAt_trace (A : LinkAtlas l Γ)
    (u : SmoothNormalSection A) (i : Fin A.count) (p : (A.param i).source) :
    linkNormalLaplacianAt A u i p =
      ∑ I : Fin 2 → Fin l, (linkChartMetric (A.param i) p.val)⁻¹ (I 0) (I 1) •
        linkChartJet (A.param i) u.val 2 p.val I := by
  simp only [linkNormalLaplacianAt, linkFrameJet, Fin.prod_univ_two]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.sum_smul, A.sum_projectedChartCoeff_mul p.property]

/-- The second fundamental form potential is symmetric in the normal values. -/
theorem LinkAtlas.inner_linkJacobiAt_potential_symm (A : LinkAtlas l Γ)
    (u v : SmoothNormalSection A) (i : Fin A.count) (p : (A.param i).source) :
    ⟪linkJacobiAt A u i p - linkNormalLaplacianAt A u i p, (v.val (A.param i p)).val⟫_ℝ =
      ⟪(u.val (A.param i p)).val, linkJacobiAt A v i p - linkNormalLaplacianAt A v i p⟫_ℝ := by
  simp only [linkJacobiAt, add_sub_cancel_left, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [real_inner_comm (u.val (A.param i p)).val]
  ring

end

end Schauder
