import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineComparison

/-! Comparison of a Hilbert-valued solution with the scalar spine barrier. -/

namespace Schauder

open scoped ContDiff Laplacian InnerProductSpace RealInnerProductSpace Topology
open Set TauCeti

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Compare the regularized norm with a supersolution of the scalar
inequality on a compact region away from the spine. -/
theorem superlinearRegularizedNorm_le_barrier {K : Set V} (hK : IsCompact K)
    {η gap : ℝ} (hη : 0 < η) (hgap : 0 < gap)
    {q f Aq : V → E} {a w : V → ℝ} {v : V → V}
    (hq : ∀ x ∈ K, ContDiffAt ℝ 2 q x) (hw : ∀ x ∈ K, ContDiffAt ℝ 2 w x)
    (ha : ∀ x ∈ K, 0 ≤ a x)
    (hangle : ∀ x ∈ K, gap * ‖q x‖ ^ 2 ≤ ⟪q x, Aq x⟫_ℝ)
    (heq : ∀ x ∈ K, a x • Δ q x + fderiv ℝ q x (v x) = f x + Aq x)
    (hineq : ∀ x ∈ K, a x * Δ w x + fderiv ℝ w x (v x) - gap * w x ≤
      -‖f x‖ - gap * η)
    (hbd : ∀ x ∈ frontier K, ‖q x‖ + η ≤ w x) :
    ∀ x ∈ K, superlinearRegularizedNorm η q x ≤ w x := by
  let u := superlinearRegularizedNorm η q - w
  have hφ (x : V) (hx : x ∈ K) : ContDiffAt ℝ 2 (superlinearRegularizedNorm η q) x :=
    contDiffAt_superlinearRegularizedNorm hη (hq x hx)
  have hu (x : V) (hx : x ∈ K) : ContDiffAt ℝ 2 u x := (hφ x hx).sub (hw x hx)
  have hcont : ContinuousOn u K := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  intro x hx
  refine sub_nonpos.mp (superlinear_le_zero_on_compact hK (a := a) (v := v) hgap hcont
    (fun y hy => hu y (interior_subset hy)) (fun y hy => ha y (interior_subset hy))
    ?_ ?_ x hx)
  · intro y hy
    have hyK := interior_subset hy
    have hφop := superlinearRegularizedNorm_gap_inequality hη hgap.le (ha y hyK)
      (hq y hyK) (v y) (f y) (Aq y) (hangle y hyK) (heq y hyK)
    have hwop := hineq y hyK
    dsimp only [u]
    rw [(hφ y hyK).laplacian_sub (hw y hyK),
      fderiv_sub ((hφ y hyK).differentiableAt (by norm_num))
        ((hw y hyK).differentiableAt (by norm_num)), ContinuousLinearMap.sub_apply]
    simp only [Pi.sub_apply]
    linarith only [hφop, hwop]
  · intro y hy
    exact sub_nonpos.mpr ((superlinearRegularizedNorm_le_norm_add hη.le q y).trans (hbd y hy))

end

end Schauder
