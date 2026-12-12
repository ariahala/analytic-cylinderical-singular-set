import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularFrameSingleColumnHessian

/-! # Angular-column elimination in the model translation Hessian -/

namespace Schauder.Analyticity

open Matrix
open scoped InnerProductSpace

noncomputable section

variable {b l d : ℕ}

/-- Adding angular columns to the base columns leaves the Gram determinant
unchanged. Orthogonal base and angular blocks then contribute multiplicatively. -/
theorem det_gram_base_add_angular
    (B : Fin b → Vec d) (E : Fin l → Vec d) (C : Matrix (Fin b) (Fin l) ℝ)
    (hBE : ∀ i j, ⟪B i, E j⟫_ℝ = 0) :
    (gram ℝ (Sum.elim (fun i => B i + ∑ j, C i j • E j) E)).det =
      (gram ℝ B).det * (gram ℝ E).det := by
  let F : Fin b ⊕ Fin l → Vec d := Sum.elim B E
  let M : Matrix (Fin b ⊕ Fin l) (Fin b ⊕ Fin l) ℝ := fromBlocks 1 C 0 1
  have heq (i : Fin b ⊕ Fin l) :
      Sum.elim (fun a => B a + ∑ j, C a j • E j) E i = ∑ j, M i j • F j := by
    cases i <;> simp [M, F, Fintype.sum_sum_type, Matrix.one_apply, ite_smul, Finset.sum_ite_eq]
  have hG : gram ℝ (Sum.elim (fun i => B i + ∑ j, C i j • E j) E) =
      M * gram ℝ F * M.transpose := by
    ext i j
    rw [gram_apply, heq, heq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Matrix.mul_apply,
      gram_apply, transpose_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    ring
  have horth : gram ℝ F = fromBlocks (gram ℝ B) 0 0 (gram ℝ E) := by
    ext i j
    cases i with
    | inl i => cases j <;> simp [F, hBE]
    | inr i =>
      cases j with
      | inl j => exact (real_inner_comm _ _).trans (hBE j i)
      | inr j => rfl
  rw [hG, det_mul, det_mul, det_transpose, show M.det = 1 by simp [M],
    horth, det_fromBlocks_zero₂₁, one_mul, mul_one]

/-- When every velocity pairs with just one base row, the tangential trace
terms leave the squared norm of each velocity orthogonal to that row. -/
theorem hasDerivAt_deriv_baseFrameArea_of_radialRow
    (F H : Fin b → Vec d) (hg : gram ℝ F = 1) (r : Fin b)
    (hrow : ∀ i j, i ≠ r → ⟪F i, H j⟫_ℝ = 0) :
    HasDerivAt (deriv (fun s : ℝ => Real.sqrt (gram ℝ (fun i => F i + s • H i)).det))
      (∑ i, (‖H i‖^2 - ⟪F r, H i⟫_ℝ ^ 2)) 0 := by
  let a (i : Fin b) := ⟪F r, H i⟫_ℝ
  let e : Fin b → ℝ := Pi.single r 1
  let K : Matrix (Fin b) (Fin b) ℝ := fun i j => ⟪F i,H j⟫_ℝ + ⟪H i,F j⟫_ℝ
  have hpair (i j : Fin b) : ⟪F i,H j⟫_ℝ = e i * a j := by
    by_cases hi : i = r
    · subst i
      simp [a,e]
    · simp [e,Pi.single_eq_of_ne hi,hrow i j hi]
  have hK : K = vecMulVec e a + vecMulVec a e := by
    ext i j
    change ⟪F i,H j⟫_ℝ + ⟪H i,F j⟫_ℝ = e i * a j + a i * e j
    rw [real_inner_comm (F j) (H i), hpair, hpair, mul_comm (e j)]
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have har : a ⬝ᵥ e = a r := dotProduct_single_one _ _
  have hra : e ⬝ᵥ a = a r := by simp [e, single_dotProduct]
  have haa : a ⬝ᵥ a = ∑ i, a i ^ 2 := by simp only [dotProduct, pow_two]
  have htr : K.trace = 2 * a r := by
    rw [hK, trace_add, trace_vecMulVec, trace_vecMulVec, har, hra, two_mul]
  have htr2 : (K*K).trace = 2*a r^2 + 2*(∑ i, a i^2) := by
    rw [hK,add_mul,mul_add,mul_add]
    simp only [trace_add, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
      smul_eq_mul, he, har, hra, haa]
    ring
  apply (hasDerivAt_deriv_affineFrameArea F H hg).congr_deriv
  change K.trace ^ 2 / 4 + (gram ℝ H).trace - (K*K).trace/2 =
    ∑ i, (‖H i‖^2 - a i^2)
  rw [htr,htr2,Finset.sum_sub_distrib]
  simp only [trace,diag_apply,gram_apply, real_inner_self_eq_norm_sq]
  ring

end
end Schauder.Analyticity
