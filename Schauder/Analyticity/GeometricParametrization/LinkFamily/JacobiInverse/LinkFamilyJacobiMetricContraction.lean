import Schauder.Geometry.Link.Jacobi.LinkJacobi
import Schauder.Geometry.Link.Jets.LinkJetNormIdentity

namespace Schauder.Analyticity

open scoped BigOperators InnerProductSpace

private theorem sum_pairings_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → κ → ℝ) (U W : ι → ℝ) :
    (∑ a, (∑ i, C i a * U i) * (∑ j, C j a * W j)) =
      ∑ i, ∑ j, (∑ a, C i a * C j a) * (U i * W j) := by
  calc
    _ = ∑ a, ∑ i, ∑ j, (C i a * C j a) * (U i * W j) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, ∑ a, (C i a * C j a) * (U i * W j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]

/-- Pairing the coordinate second form with two inverse metrics gives the
projected-frame second-form potential used in `linkJacobiAt`. -/
theorem sum_inverseMetric_mul_secondForm_eq_frame {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) (p : (A.param i).source) (u w : Vec d) :
    let H := (linkChartMetric (A.param i) p.val)⁻¹
    let K (v : Vec d) : Matrix (Fin l) (Fin l) ℝ :=
      fun a b => ⟪linkSecondFormCoord A i p a b, v⟫_ℝ
    (∑ a : Fin l, ∑ b : Fin l, (H * K u * H) a b * K w a b) =
      ∑ α : Fin d, ∑ β : Fin d,
        ⟪linkSecondFormFrame A i p α β, u⟫_ℝ * ⟪linkSecondFormFrame A i p α β, w⟫_ℝ := by
  intro H K
  let c := projectedChartCoeff (A.param i) p.val
  let C (I : Fin l × Fin l) (ab : Fin d × Fin d) : ℝ := c I.1 ab.1 * c I.2 ab.2
  have hParseval (a b : Fin l) : ∑ k : Fin d, c a k * c b k = H a b :=
    A.sum_projectedChartCoeff_mul p.property a b
  have hSymm (a b : Fin l) : H a b = H b a := by
    rw [← hParseval a b, ← hParseval b a]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hCoeff (I J : Fin l × Fin l) :
      (∑ ab : Fin d × Fin d, C I ab * C J ab) = H I.1 J.1 * H I.2 J.2 := by
    rw [Fintype.sum_prod_type, ← hParseval I.1 J.1, ← hParseval I.2 J.2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by
      dsimp only [C]
      ring
  have hInner (ab : Fin d × Fin d) (v : Vec d) :
      ⟪linkSecondFormFrame A i p ab.1 ab.2, v⟫_ℝ =
        ∑ I : Fin l × Fin l, C I ab * K v I.1 I.2 := by
    rw [Fintype.sum_prod_type]
    simp only [linkSecondFormFrame, sum_inner, real_inner_smul_left, K, C, c]
  symm
  calc
    _ = ∑ ab : Fin d × Fin d,
          (∑ I : Fin l × Fin l, C I ab * K w I.1 I.2) *
            (∑ J : Fin l × Fin l, C J ab * K u J.1 J.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← hInner (a, b) w, ← hInner (a, b) u, mul_comm]
    _ = ∑ I : Fin l × Fin l, ∑ J : Fin l × Fin l,
          (H I.1 J.1 * H I.2 J.2) * (K w I.1 I.2 * K u J.1 J.2) := by
      rw [sum_pairings_eq]
      simp only [hCoeff]
    _ = _ := by
      rw [mul_assoc H (K u) H]
      simp only [Fintype.sum_prod_type, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hSymm j b]
      ring

end Schauder.Analyticity
