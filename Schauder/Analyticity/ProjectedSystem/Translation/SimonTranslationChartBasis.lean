import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanModelMetric
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartLinearJacobian

/-! # Computing the Euclidean Simon Jacobian in base and angular columns -/

namespace Schauder.Analyticity

open scoped InnerProductSpace
noncomputable section

variable {l k n D : ℕ}

/-- Squared Jacobian of a Simon chart map in the radial–axial and angular
coordinate frame. The base and angular parts are independently indexed. -/
theorem regularChartJacobian_sq_eq_simonBaseAngularGram
    (hk : k = l + 1) (L : Vec (k+n) →L[ℝ] Vec D) :
    let T := simonEuclideanChartCoords n hk
    let f : Fin (n+1) ⊕ Fin l → Vec D := Sum.elim
      (fun j => L (T.symm (coordDir n j, 0)))
      (fun a => L (T.symm (0, EuclideanSpace.single a 1)))
    regularChartJacobian L ^ 2 = (Matrix.gram ℝ f).det := by
  intro T f
  let b : Fin (n+1) ⊕ Fin l → Vec (k+n) := Sum.elim
    (fun j => T.symm (coordDir n j, 0))
    (fun a => T.symm (0, EuclideanSpace.single a 1))
  have hi (u v : Point n × Vec l) :
      ⟪T.symm u,T.symm v⟫_ℝ = u.1.1 * v.1.1 + ⟪u.1.2,v.1.2⟫_ℝ + ⟪u.2,v.2⟫_ℝ := by
    rw [inner_simonEuclideanChartCoords n hk]
    change (T (T.symm u)).1.1 * (T (T.symm v)).1.1 + _ + _ = _
    rw [T.apply_symm_apply,T.apply_symm_apply]
  have hb : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro a c
    cases a with
    | inl i =>
      cases c with
      | inl j =>
        simp only [b, Sum.elim_inl, hi, Sum.inl.injEq]
        induction i using Fin.cases <;> induction j using Fin.cases <;>
          simp [coordDir, radialDir, tangentDir, EuclideanSpace.inner_single_left, PiLp.single_apply,
            eq_comm]
      | inr j => simp only [b, Sum.elim_inl, Sum.elim_inr, hi]; simp
    | inr i =>
      cases c with
      | inl j => simp only [b, Sum.elim_inl, Sum.elim_inr, hi]; simp
      | inr j =>
        simp only [b, Sum.elim_inr, hi, Sum.inr.injEq]
        simp [EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]
  have hcard : Fintype.card (Fin (n+1) ⊕ Fin l) = Module.finrank ℝ (Vec (k+n)) := by
    simp [Vec, hk, Nat.add_comm, Nat.add_left_comm]
  let B := OrthonormalBasis.mk hb (hb.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have h := L.toLinearMap.normDet_sq_eq_det_gram B
  have hB : ⇑B = b := OrthonormalBasis.coe_mk _ _
  have hf : (fun j => L (b j)) = f := by funext j; cases j <;> rfl
  simpa only [regularChartJacobian_eq_normDet, ContinuousLinearMap.coe_coe, hB, hf,
    RCLike.ofReal_real_eq_id, id_eq] using h

end
end Schauder.Analyticity
