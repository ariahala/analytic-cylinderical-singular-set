import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonFrozenProfileBounds

/-! # Lower Hölder exponents for the same frozen profiles -/

namespace Schauder.Analyticity

open Metric

variable {l d n k s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {τ σ α M : ℝ} {Φ : Vec n → Vec d}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {χ : ball (0 : Vec n) τ → SmoothNormalSection A}

/-- On a spine ball of diameter at most one, lowering the Hölder exponent
preserves the inhomogeneous estimate for the same frozen fields and constant. -/
theorem FrozenSimonHolderEstimate.of_le_exponent
    (h : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ M)
    (hτ : 2 * τ ≤ 1) (hα : 0 ≤ α) (hασ : α ≤ σ) :
    FrozenSimonHolderEstimate A hsphere k s Φ q χ α M := by
  refine ⟨h.1, fun y z => (h.2 y z).trans ?_⟩
  have hM : 0 ≤ M := (by positivity : 0 ≤
    ‖smoothLinkSobolev A hsphere (s+2) (χ y)‖ + ‖(q y).center‖ + ‖fderiv ℝ Φ y.val‖ +
      ‖(q y).label‖).trans (h.1 y)
  have hd : dist y.val z.val ≤ 1 := calc
    dist y.val z.val ≤ dist y.val 0 + dist 0 z.val := dist_triangle _ _ _
    _ ≤ 1 := by
      rw [dist_comm (0 : Vec n) z.val]
      linarith only [mem_ball.mp y.property, mem_ball.mp z.property, hτ]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd hα hασ) hM

end Schauder.Analyticity
