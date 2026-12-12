import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularRelativeFrameHessian
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Splitting the base and angular blocks of the pure normal frame Hessian -/

namespace Schauder.Analyticity

open scoped InnerProductSpace

private theorem relativeFrameHessian_fintype {I : Type*} [Fintype I] [DecidableEq I]
    {D : ℕ} (F H : I → Vec D) (hF : 0 < (Matrix.gram ℝ F).det) :
    let G := Matrix.gram ℝ F
    let K : Matrix I I ℝ := fun i j => ⟪F i,H j⟫_ℝ + ⟪H i,F j⟫_ℝ
    let S := G⁻¹ * K
    HasDerivAt (deriv (fun t : ℝ =>
      Real.sqrt (Matrix.gram ℝ (fun i => F i+t • H i)).det / Real.sqrt G.det))
      (S.trace^2/4 + (G⁻¹ * Matrix.gram ℝ H).trace - (S*S).trace/2) 0 := by
  classical
  intro G K S
  let e := (Fintype.equivFin I).symm
  have hdet (f : I → Vec D) :
      (Matrix.gram ℝ (fun j => f (e j))).det = (Matrix.gram ℝ f).det :=
    Matrix.det_reindex_self e.symm (Matrix.gram ℝ f)
  have htr (M : Matrix I I ℝ) : (M.submatrix e e).trace = M.trace :=
    e.sum_comp (fun i => M i i)
  have he := hasDerivAt_deriv_relativeAffineFrameArea (fun j => F (e j)) (fun j => H (e j))
    (by rwa [hdet])
  change HasDerivAt (deriv (fun t : ℝ =>
    Real.sqrt (Matrix.gram ℝ (fun j => F (e j)+t • H (e j))).det /
      Real.sqrt (Matrix.gram ℝ (fun j => F (e j))).det))
    ((((G.submatrix e e)⁻¹ * K.submatrix e e).trace)^2/4 +
      ((G.submatrix e e)⁻¹ * (Matrix.gram ℝ H).submatrix e e).trace -
      (((G.submatrix e e)⁻¹ * K.submatrix e e) * ((G.submatrix e e)⁻¹ * K.submatrix e e)).trace/2) 0 at he
  simpa only [show ∀ t : ℝ, (Matrix.gram ℝ (fun j => F (e j)+t • H (e j))).det =
    (Matrix.gram ℝ (fun j => F j+t • H j)).det from fun t => hdet (fun j => F j+t • H j),
    hdet, Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv, htr] using he

/-- If the base frame is orthonormal and its first-order inner products with
the variation all vanish, the second derivative is the sum of the base-speed
energy and the second derivative of the relative angular area. -/
theorem hasDerivAt_deriv_modelHeightFrameBlocks {m l D : ℕ}
    (F H : Fin m ⊕ Fin l → Vec D)
    (hbase : Matrix.gram ℝ (fun a => F (.inl a)) = 1)
    (hcross : ∀ a j, ⟪F (.inl a),F (.inr j)⟫_ℝ = 0)
    (hstrain : ∀ a j, ⟪F (.inl a),H j⟫_ℝ + ⟪H (.inl a),F j⟫_ℝ = 0)
    (hreg : 0 < (Matrix.gram ℝ (fun j => F (.inr j))).det) :
    let angular (t : ℝ) := Real.sqrt (Matrix.gram ℝ (fun j => F (.inr j)+t • H (.inr j))).det /
      Real.sqrt (Matrix.gram ℝ (fun j => F (.inr j))).det
    HasDerivAt (deriv (fun t : ℝ => Real.sqrt (Matrix.gram ℝ (fun j => F j+t • H j)).det /
      Real.sqrt (Matrix.gram ℝ F).det))
      ((∑ a, ‖H (.inl a)‖^2) + deriv (deriv angular) 0) 0 := by
  intro angular
  let g := Matrix.gram ℝ (fun j => F (.inr j))
  let K : Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ := fun a b => ⟪F a,H b⟫_ℝ + ⟪H a,F b⟫_ℝ
  let ka := K.toBlocks₂₂
  let Q := Matrix.gram ℝ H
  have hG : Matrix.gram ℝ F = Matrix.fromBlocks 1 0 0 g := by
    ext (a|i) (b|j)
    · exact congrFun (congrFun hbase a) b
    · exact hcross a j
    · exact (real_inner_comm _ _).trans (hcross b i)
    · rfl
  have hK : K = Matrix.fromBlocks 0 0 0 ka := by
    ext (a|i) (b|j)
    · exact hstrain a (.inl b)
    · exact hstrain a (.inr j)
    · change ⟪_,_⟫_ℝ + ⟪_,_⟫_ℝ = 0
      rw [show ⟪F (.inr i),H (.inl b)⟫_ℝ = ⟪H (.inl b),F (.inr i)⟫_ℝ from real_inner_comm _ _,
        show ⟪H (.inr i),F (.inl b)⟫_ℝ = ⟪F (.inl b),H (.inr i)⟫_ℝ from real_inner_comm _ _, add_comm]
      exact hstrain b (.inr i)
    · rfl
  have hi : (Matrix.gram ℝ F)⁻¹ = Matrix.fromBlocks 1 0 0 g⁻¹ := by
    rw [hG, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff]
    · simp
    · exact iff_of_true isUnit_one (g.isUnit_iff_isUnit_det.mpr hreg.ne'.isUnit)
  have hdet : 0 < (Matrix.gram ℝ F).det := by
    simpa only [hG,Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,one_mul] using hreg
  have htr (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin m) (Fin l) ℝ)
      (P : Matrix (Fin l) (Fin m) ℝ) (T : Matrix (Fin l) (Fin l) ℝ) :
      (Matrix.fromBlocks M N P T).trace = M.trace+T.trace :=
    Fintype.sum_sum_type _
  have hnorm : Q.toBlocks₁₁.trace = ∑ a, ‖H (.inl a)‖^2 :=
    Finset.sum_congr rfl fun a _ => real_inner_self_eq_norm_sq (H (.inl a))
  have hsq : (Matrix.gram ℝ F)⁻¹ * K = Matrix.fromBlocks 0 0 0 (g⁻¹ * ka) := by
    rw [hi,hK,Matrix.fromBlocks_multiply]
    simp
  have hQ : ((Matrix.gram ℝ F)⁻¹ * Q).trace = Q.toBlocks₁₁.trace + (g⁻¹*Q.toBlocks₂₂).trace := by
    conv_lhs => rw [hi, ← Matrix.fromBlocks_toBlocks Q,Matrix.fromBlocks_multiply,htr]
    simp
  have ha := hasDerivAt_deriv_relativeAffineFrameArea (fun j => F (.inr j)) (fun j => H (.inr j)) hreg
  have ha' : deriv (deriv angular) 0 =
      (g⁻¹*ka).trace^2/4 + (g⁻¹*Q.toBlocks₂₂).trace - ((g⁻¹*ka)*(g⁻¹*ka)).trace/2 := ha.deriv
  apply (relativeFrameHessian_fintype F H hdet).congr_deriv
  change ((Matrix.gram ℝ F)⁻¹*K).trace^2/4 + ((Matrix.gram ℝ F)⁻¹*Q).trace -
    (((Matrix.gram ℝ F)⁻¹*K)*((Matrix.gram ℝ F)⁻¹*K)).trace/2 = _
  rw [hsq,hQ,ha',Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,htr,Matrix.trace_zero,hnorm]
  ring

end Schauder.Analyticity
