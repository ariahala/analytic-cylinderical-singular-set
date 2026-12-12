import Schauder.PDE.Radial.Coordinates.FlatCartesianChart

namespace Schauder

open Set
open scoped NNReal

/-- Each block of the flat Cartesian split is bounded by the original norm. -/
theorem finAddEquivProd_norm_le (k n : ℕ) (x : Vec (k + n)) :
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    ‖(L x).1‖ ≤ ‖x‖ ∧ ‖(L x).2‖ ≤ ‖x‖ := by
  intro L
  have h := (finAddEquivProd_volume_and_norm k n).2 x
  exact ⟨
    le_of_sq_le_sq (by rw [h]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _),
    le_of_sq_le_sq (by rw [h]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)⟩

/-- The product norm of the Cartesian split is bounded by the flat norm. -/
theorem lipschitzWith_finAddEquivProd (k n : ℕ) :
    LipschitzWith 1 (EuclideanSpace.finAddEquivProd : Vec (k + n) → Vec k × Vec n) := by
  let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist (L x) (L y) ≤ ((1 : ℝ≥0) : ℝ) * dist x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul, Prod.norm_def]
  exact max_le (finAddEquivProd_norm_le k n (x - y)).1
    (finAddEquivProd_norm_le k n (x - y)).2

/-- Flat balls map into product cylinders of the same radius. -/
theorem mapsTo_finAddEquivProd_ball (k n : ℕ) (R : ℝ) :
    MapsTo (EuclideanSpace.finAddEquivProd : Vec (k + n) → Vec k × Vec n)
      (Metric.ball 0 R) (Metric.ball 0 R ×ˢ Metric.ball 0 R) := by
  intro x hx
  have h := finAddEquivProd_norm_le k n x
  have hx' : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  simpa only [mem_prod, Metric.mem_ball, dist_zero_right] using
    And.intro (h.1.trans_lt hx') (h.2.trans_lt hx')

/-- Pulling a Hölder function back from the product cylinder to the flat ball
preserves its Hölder constant. -/
theorem holderOnWith_comp_finAddEquivProd {k n : ℕ} {Y : Type*} [PseudoEMetricSpace Y]
    {f : Vec k × Vec n → Y} {C α : ℝ≥0} {R : ℝ}
    (hf : HolderOnWith C α f (Metric.ball 0 R ×ˢ Metric.ball 0 R)) :
    HolderOnWith C α
      (f ∘ (EuclideanSpace.finAddEquivProd : Vec (k + n) → Vec k × Vec n)) (Metric.ball 0 R) := by
  intro x hx y hy
  apply hf.edist_le_of_le (mapsTo_finAddEquivProd_ball k n R hx)
    (mapsTo_finAddEquivProd_ball k n R hy)
  simpa only [ENNReal.coe_one, one_mul] using (lipschitzWith_finAddEquivProd k n).edist_le_mul x y

end Schauder
