import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyJacobiMetricContraction

namespace Schauder.Analyticity

open scoped BigOperators InnerProductSpace

set_option maxHeartbeats 600000 in
/-- Varying the inverse metric in the spherical curvature trace gives twice
the second fundamental form potential of the Jacobi operator. -/
theorem sum_inverseMetricVariation_smul_secondForm_eq_two_potential {l d : ℕ}
    {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (i : Fin A.count) (p : (A.param i).source) (u : Vec d) :
    let H := (linkChartMetric (A.param i) p.val)⁻¹
    let Dg : Matrix (Fin l) (Fin l) ℝ :=
      fun a b => -2 * ⟪u, linkSecondFormCoord A i p a b⟫_ℝ
    (∑ a : Fin l, ∑ b : Fin l, (-(H * Dg * H)) a b • linkSecondFormCoord A i p a b) =
      (2 : ℝ) • ∑ α : Fin d, ∑ β : Fin d,
        ⟪linkSecondFormFrame A i p α β, u⟫_ℝ • linkSecondFormFrame A i p α β := by
  intro H Dg
  let K : Matrix (Fin l) (Fin l) ℝ := fun a b => ⟪linkSecondFormCoord A i p a b, u⟫_ℝ
  have hDg : Dg = (-2 : ℝ) • K := by
    ext a b
    change -2 * ⟪u, linkSecondFormCoord A i p a b⟫_ℝ =
      -2 * ⟪linkSecondFormCoord A i p a b, u⟫_ℝ
    rw [real_inner_comm u (linkSecondFormCoord A i p a b)]
  have hInv : -(H * Dg * H) = (2 : ℝ) • (H * K * H) := by
    calc
      _ = -((-2 : ℝ) • (H * K * H)) := by rw [hDg, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [← neg_smul, neg_neg]
  rw [hInv]
  apply ext_inner_right ℝ
  intro w
  have hPair := sum_inverseMetric_mul_secondForm_eq_frame A i p u w
  change (∑ a : Fin l, ∑ b : Fin l, (H * K * H) a b * ⟪linkSecondFormCoord A i p a b, w⟫_ℝ) =
    ∑ a : Fin d, ∑ b : Fin d,
      ⟪linkSecondFormFrame A i p a b, u⟫_ℝ * ⟪linkSecondFormFrame A i p a b, w⟫_ℝ at hPair
  simp only [sum_inner, real_inner_smul_left, Matrix.smul_apply, smul_eq_mul, mul_assoc (2 : ℝ),
    Finset.mul_sum]
  simpa only [Finset.mul_sum] using congrArg (fun r : ℝ => 2 * r) hPair

end Schauder.Analyticity
