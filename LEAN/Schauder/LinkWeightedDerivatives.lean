import Schauder.Geometry.Link.Sobolev.LinkSobolevOperator

/-!
# Weighted cylinder derivatives for angular Sobolev sections

Take the cylinder derivatives in the Sobolev space in which the solution is
differentiable. An array at a higher Sobolev order represents the same
derivative if its components agree after forgetting the extra angular
derivative orders.
-/

namespace Schauder

noncomputable section

variable {n l d : ℕ} {Γ : Set (Vec d)}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The array `r Du`, with the sum-of-squares norm over the cylinder
directions. -/
def rCylGradient (u : Point n → E) (p : Point n) :
    PiLp 2 (fun _ : Fin (n + 1) => E) :=
  p.1 • cylGradient u p

/-- The array `r² D²u`, with the sum-of-squares norm over both cylinder
derivative indices. `weightedHessian` already supplies one factor of `r`. -/
def rSqCylHessian (u : Point n → E) (p : Point n) :
    PiLp 2 (fun _ : Fin (n + 1) => PiLp 2 (fun _ : Fin (n + 1) => E)) :=
  p.1 • weightedHessian u p

/-- A higher-order Sobolev array agrees with a lower-order array when each
component agrees after discarding the extra angular derivative orders. -/
def agrees_array_at_lower_order (A : LinkAtlas l Γ) {r s : ℕ} (h : r ≤ s)
    {ι : Type*} [Fintype ι]
    (u : PiLp 2 (fun _ : ι => LinkSobolev A s))
    (v : PiLp 2 (fun _ : ι => LinkSobolev A r)) : Prop :=
  ∀ i : ι, agrees_at_lower_order A h (u i) (v i)

end

end Schauder
