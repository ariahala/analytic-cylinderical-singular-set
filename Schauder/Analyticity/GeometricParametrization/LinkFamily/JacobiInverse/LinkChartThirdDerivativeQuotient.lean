import Schauder.Basic
import TauCeti.Topology.MetricSpace.Holder

/-! # Directional chart difference quotients on nested balls -/

namespace Schauder.Analyticity

open Metric Set
open scoped NNReal

noncomputable section

variable {n : ℕ}

private abbrev dir (k : Fin n) : Vec n := EuclideanSpace.single k 1

/-- The forward quotient in one Euclidean chart direction. -/
def chartDiffQuot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin n) (h : ℝ) (f : Vec n → E) (x : Vec n) : E :=
  h⁻¹ • (f (x + h • dir k) - f x)

private theorem norm_step (k : Fin n) {h : ℝ} (hh : 0 ≤ h) :
    ‖h • dir k‖ = h := by
  simp [dir, norm_smul, Real.norm_of_nonneg hh]

theorem chartDiffQuot_shift_mem {c x v : Vec n} {r : ℝ}
    (hx : x ∈ ball c (2*r)) (hv : ‖v‖ ≤ r) : x + v ∈ ball c (3*r) := by
  rw [mem_ball, dist_eq_norm] at hx ⊢
  rw [show x + v - c = x - c + v by abel]
  linarith only [norm_add_le (x-c) v, hx, hv]

/-- A Lipschitz bound for the original function controls every quotient independently of the step. -/
theorem norm_chartDiffQuot_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec n → E} {c : Vec n} {r h : ℝ} {L : ℝ≥0} (k : Fin n)
    (hh : 0 < h) (hhr : h ≤ r) (hf : LipschitzOnWith L f (closedBall c (3*r)))
    {x : Vec n} (hx : x ∈ ball c (2*r)) : ‖chartDiffQuot k h f x‖ ≤ L := by
  have hs := chartDiffQuot_shift_mem hx ((norm_step k hh.le).le.trans hhr)
  have hx' : x ∈ closedBall c (3*r) := ball_subset_closedBall (ball_subset_ball (by linarith) hx)
  have hb := hf.dist_le_mul _ (ball_subset_closedBall hs) _ hx'
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_step k hh.le] at hb
  rw [chartDiffQuot, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_eq_div]
  exact (div_le_iff₀ hh).2 hb

/-- The Hölder seminorm of a quotient is bounded by that of the derivative on the
larger ball. Apply the mean value inequality to the difference of two translates. -/
theorem holderOnWith_chartDiffQuot_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec n → E} {c : Vec n} {r h : ℝ} {L β : ℝ≥0} (k : Fin n)
    (hh : 0 < h) (hhr : h ≤ r) (hf : DifferentiableOn ℝ f (ball c (3*r)))
    (hD : HolderOnWith L β (fderiv ℝ f) (closedBall c (3*r))) :
    HolderOnWith L β (chartDiffQuot k h f) (ball c (2*r)) := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  let g := fun v : Vec n => f (x+v) - f (y+v)
  have hmem (z : Vec n) (hz : z ∈ ball c (2*r)) (v : Vec n) (hv : v ∈ closedBall 0 h) :
      z + v ∈ ball c (3*r) :=
    chartDiffQuot_shift_mem hz ((by simpa only [mem_closedBall, dist_zero_right] using hv : ‖v‖ ≤ h).trans hhr)
  have hg (v : Vec n) (hv : v ∈ closedBall 0 h) :
      HasFDerivAt g (fderiv ℝ f (x+v) - fderiv ℝ f (y+v)) v := by
    have hc (z : Vec n) (hz : z ∈ ball c (2*r)) :
        HasFDerivAt (fun w => f (z+w)) (fderiv ℝ f (z+v)) v := by
      exact (hasFDerivAt_comp_add_left z).2
        (hf.differentiableAt (isOpen_ball.mem_nhds (hmem z hz v hv))).hasFDerivAt
    exact (hc x hx).sub (hc y hy)
  have hbound (v : Vec n) (hv : v ∈ closedBall 0 h) :
      ‖fderiv ℝ g v‖ ≤ (L : ℝ) * dist x y ^ (β : ℝ) := by
    rw [(hg v hv).fderiv, ← dist_eq_norm]
    simpa only [dist_add_right] using hD.dist_le
      (ball_subset_closedBall (hmem x hx v hv)) (ball_subset_closedBall (hmem y hy v hv))
  have hm := (convex_closedBall (0 : Vec n) h).norm_image_sub_le_of_norm_fderiv_le
    (fun v hv => (hg v hv).differentiableAt) hbound (mem_closedBall_self hh.le)
    (show h • dir k ∈ closedBall 0 h by simp only [mem_closedBall, dist_zero_right, norm_step k hh.le, le_refl])
  have he : chartDiffQuot k h f x - chartDiffQuot k h f y = h⁻¹ • (g (h • dir k) - g 0) := by
    simp only [chartDiffQuot, g, add_zero, ← smul_sub]
    congr 1
    abel
  rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_eq_div]
  exact (div_le_iff₀ hh).2 (by simpa only [sub_zero, norm_step k hh.le] using hm)

theorem iteratedFDeriv_two_chartDiffQuot {f : Vec n → ℝ} {x : Vec n} (k : Fin n) (h : ℝ)
    (hx : ContDiffAt ℝ 2 f x) (hs : ContDiffAt ℝ 2 f (x + h • dir k)) :
    iteratedFDeriv ℝ 2 (chartDiffQuot k h f) x = chartDiffQuot k h (iteratedFDeriv ℝ 2 f) x := by
  have ht : ContDiffAt ℝ 2 (fun y => f (y + h • dir k)) x :=
    hs.comp x (contDiffAt_id.add contDiffAt_const)
  change iteratedFDeriv ℝ 2 (fun y => h⁻¹ • (f (y + h • dir k) - f y)) x = _
  rw [iteratedFDeriv_const_smul_apply' (ht.sub hx), fun_iteratedFDeriv_sub_apply ht hx,
    iteratedFDeriv_comp_add_right]
  rfl

end

end Schauder.Analyticity
