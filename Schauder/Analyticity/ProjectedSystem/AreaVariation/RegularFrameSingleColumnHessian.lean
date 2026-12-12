import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularFrameSecondVariation

/-! # The area Hessian when only one orthonormal-frame column moves -/

namespace Schauder.Analyticity

open Matrix
open scoped InnerProductSpace

variable {N D : ℕ}

/-- Varying one orthonormal-frame column by `w` gives the squared norm of its
normal component as the second derivative of the Gram area density. -/
theorem hasDerivAt_deriv_singleColumnFrameArea
    (F : Fin N → Vec D) (hF : Matrix.gram ℝ F = 1) (j : Fin N) (w : Vec D) :
    HasDerivAt (deriv (fun t : ℝ =>
      Real.sqrt (Matrix.gram ℝ (fun i => F i + t • (Pi.single j w : Fin N → Vec D) i)).det))
      (‖w‖ ^ 2 - ∑ i, ⟪F i,w⟫_ℝ ^ 2) 0 := by
  let H : Fin N → Vec D := Pi.single j w
  let a : Fin N → ℝ := fun i => ⟪F i,w⟫_ℝ
  let e : Fin N → ℝ := Pi.single j 1
  let K : Matrix (Fin N) (Fin N) ℝ := fun i k => ⟪F i,H k⟫_ℝ + ⟪H i,F k⟫_ℝ
  have hK : K = vecMulVec a e + vecMulVec e a := by
    ext i k
    by_cases hi : i = j <;> by_cases hk : k = j <;>
      simp [K, H, a, e, vecMulVec_apply, Pi.single_apply, hi, hk, real_inner_comm w (F k)]
    exact real_inner_comm _ _
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hae : a ⬝ᵥ e = a j := by exact dotProduct_single_one _ _
  have hea : e ⬝ᵥ a = a j := by simp [e, single_dotProduct]
  have haa : a ⬝ᵥ a = ∑ i, a i ^ 2 := by simp only [dotProduct, pow_two]
  have htrace : K.trace = 2 * a j := by
    rw [hK, trace_add, trace_vecMulVec, trace_vecMulVec, hae, hea, two_mul]
  have htraceSq : (K * K).trace = 2 * a j ^ 2 + 2 * (∑ i, a i ^ 2) := by
    rw [hK, add_mul, mul_add, mul_add]
    simp only [trace_add, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
      smul_eq_mul, he, hae, hea, haa]
    ring
  have hH : (Matrix.gram ℝ H).trace = ‖w‖ ^ 2 := by
    rw [show H = Pi.single j w from rfl, Matrix.gram_single, Matrix.trace_single_eq_same,
      real_inner_self_eq_norm_sq]
  apply (hasDerivAt_deriv_affineFrameArea F H hF).congr_deriv
  change K.trace ^ 2 / 4 + (Matrix.gram ℝ H).trace - (K*K).trace / 2 =
    ‖w‖ ^ 2 - ∑ i, a i ^ 2
  rw [htrace, hH, htraceSq]
  ring

/-- The residual after subtracting the orthonormal-frame projection is
orthogonal to each frame vector. -/
theorem inner_singleColumn_normalResidual
    (F : Fin N → Vec D) (hF : Matrix.gram ℝ F = 1) (w : Vec D) (i : Fin N) :
    ⟪F i, w - ∑ k, ⟪F k,w⟫_ℝ • F k⟫_ℝ = 0 := by
  have ho := Matrix.gram_eq_one_iff_orthonormal.mp hF
  rw [inner_sub_right, ho.inner_right_fintype, sub_self]

/-- The expression in the single-column Hessian is the squared norm of the
orthogonal residual of the moving column. -/
theorem sq_norm_singleColumn_normalResidual
    (F : Fin N → Vec D) (hF : Matrix.gram ℝ F = 1) (w : Vec D) :
    ‖w - ∑ k, ⟪F k,w⟫_ℝ • F k‖ ^ 2 = ‖w‖ ^ 2 - ∑ i, ⟪F i,w⟫_ℝ ^ 2 := by
  let a : Fin N → ℝ := fun i => ⟪F i,w⟫_ℝ
  let T : Vec D := ∑ i, a i • F i
  have ho := Matrix.gram_eq_one_iff_orthonormal.mp hF
  have hT (i : Fin N) : ⟪F i,T⟫_ℝ = a i := ho.inner_right_fintype a i
  have hwT : ⟪w,T⟫_ℝ = ∑ i, a i ^ 2 := by
    change ⟪w, ∑ i, a i • F i⟫_ℝ = _
    simp only [inner_sum, real_inner_smul_right, real_inner_comm w, a, pow_two]
  have hTT : ‖T‖ ^ 2 = ∑ i, a i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ i, a i • F i,T⟫_ℝ = _
    simp only [sum_inner, real_inner_smul_left, hT, pow_two]
  change ‖w - T‖ ^ 2 = ‖w‖ ^ 2 - ∑ i, a i ^ 2
  rw [norm_sub_sq_real, hwT, hTT]
  ring

/-- The single-column area Hessian is the squared length of the normal
projection of its velocity. -/
theorem hasDerivAt_deriv_singleColumnFrameArea_normal
    (F : Fin N → Vec D) (hF : Matrix.gram ℝ F = 1) (j : Fin N) (w : Vec D) :
    HasDerivAt (deriv (fun t : ℝ =>
      Real.sqrt (Matrix.gram ℝ (fun i => F i + t • (Pi.single j w : Fin N → Vec D) i)).det))
      (‖w - ∑ i, ⟪F i,w⟫_ℝ • F i‖ ^ 2) 0 := by
  rw [sq_norm_singleColumn_normalResidual F hF w]
  exact hasDerivAt_deriv_singleColumnFrameArea F hF j w

/-- For a model tangent plane presented by an orthonormal basis, the same
one-column Hessian is the squared norm of the ambient normal projection.
The velocity may in particular be a transverse translation column. -/
theorem hasDerivAt_deriv_singleColumnFrameArea_starProjection
    (T : Submodule ℝ (Vec D)) (B : OrthonormalBasis (Fin N) ℝ T)
    (j : Fin N) (w : Vec D) :
    HasDerivAt (deriv (fun t : ℝ =>
      Real.sqrt (Matrix.gram ℝ (fun i => (B i : Vec D) +
        t • (Pi.single j w : Fin N → Vec D) i)).det))
      (‖Tᗮ.starProjection w‖ ^ 2) 0 := by
  let F : Fin N → Vec D := fun i => (B i : Vec D)
  have hg : Matrix.gram ℝ F = 1 := by
    ext i k
    change inner ℝ (B i) (B k) = (1 : Matrix (Fin N) (Fin N) ℝ) i k
    rw [orthonormal_iff_ite.mp B.orthonormal, Matrix.one_apply]
  have hp : T.starProjection w = ∑ i, ⟪F i,w⟫_ℝ • F i := by
    rw [B.starProjection_eq_sum_rankOne]
    simp only [sum_apply, InnerProductSpace.rankOne_apply, F]
  rw [Submodule.starProjection_orthogonal_val, hp]
  exact hasDerivAt_deriv_singleColumnFrameArea_normal F hg j w

end Schauder.Analyticity
