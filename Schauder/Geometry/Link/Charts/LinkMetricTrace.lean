import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Trace

/-! The trace of a bilinear pairing in a coordinate basis for a link metric. -/

namespace Schauder

open Module
open Matrix
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype ι] [DecidableEq ι]

/-- The inverse Gram matrix recovers basis coefficients from inner products. -/
theorem basis_repr_eq_inverse_gram_mulVec (b : Basis ι ℝ V) (v : V) :
    ⇑(b.repr v) = (Matrix.gram ℝ b)⁻¹ *ᵥ (fun j => ⟪b j, v⟫_ℝ) := by
  let g := Matrix.gram ℝ b
  have hg := Matrix.posDef_gram_of_linearIndependent b.linearIndependent
  have hpair : g *ᵥ ⇑(b.repr v) = fun j => ⟪b j, v⟫_ℝ := by
    funext i
    change (∑ j, ⟪b i, b j⟫_ℝ * b.repr v j) = ⟪b i, v⟫_ℝ
    calc
      _ = ⟪b i, ∑ j, b.repr v j • b j⟫_ℝ := by
        simp only [inner_sum, real_inner_smul_right, mul_comm]
      _ = _ := congrArg (fun z => ⟪b i, z⟫_ℝ) (b.sum_repr v)
  change _ = g⁻¹ *ᵥ _
  rw [← hpair, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hg.det_pos.ne'.isUnit,
    Matrix.one_mulVec]

/-- The trace of an endomorphism in a nonorthonormal basis contracts the
associated bilinear pairing with the inverse Gram matrix. -/
theorem trace_eq_sum_inverse_gram_inner (b : Basis ι ℝ V) (T : V →ₗ[ℝ] V) :
    let g : Matrix ι ι ℝ := fun i j => ⟪b i, b j⟫_ℝ
    LinearMap.trace ℝ V T =
      ∑ i, ∑ j, g⁻¹ i j * ⟪b j, T (b i)⟫_ℝ := by
  intro g
  let B := LinearMap.toMatrix b b T
  let H : Matrix ι ι ℝ := fun i j => ⟪b i, T (b j)⟫_ℝ
  have hG : g.PosDef := Matrix.posDef_gram_of_linearIndependent b.linearIndependent
  have hH : g * B = H := by
    ext i j
    change (∑ k, ⟪b i, b k⟫_ℝ * B k j) = ⟪b i, T (b j)⟫_ℝ
    simp only [B, LinearMap.toMatrix_apply]
    calc
      _ = ⟪b i, ∑ k, (b.repr (T (b j))) k • b k⟫_ℝ := by
        simp only [inner_sum, real_inner_smul_right, mul_comm]
      _ = _ := congrArg (fun z => ⟪b i, z⟫_ℝ) (b.sum_repr (T (b j)))
  have heq : g⁻¹ * H = B := by
    rw [← hH, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul g hG.det_pos.ne'.isUnit, one_mul]
  calc
    _ = Matrix.trace B := LinearMap.trace_eq_matrix_trace ℝ b T
    _ = Matrix.trace (g⁻¹ * H) := congrArg Matrix.trace heq.symm
    _ = _ := rfl

end Schauder
