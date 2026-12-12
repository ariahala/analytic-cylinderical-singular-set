import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Schauder.PDE.Interior.WeakDivergenceCutoffIdentity
import Schauder.PDE.Interior.WeakDivergenceCutoffFluxHolder

namespace Schauder

open scoped ContDiff

/-- A smooth cutoff supported inside the unit ball, with zero derivative
within distance `1 / 8` of every point in the evaluation ball. -/
theorem exists_interiorSchauder_cutoff_with_separation (n : ℕ) :
    ∃ χ : Vec n → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball (0 : Vec n) 1 ∧
      (∀ y ∈ Metric.ball (0 : Vec n) (7 / 8), χ y = 1) ∧
      (∀ x ∈ Metric.ball (0 : Vec n) (3 / 4), ∀ y : Vec n,
        ‖x - y‖ < (1 / 8 : ℝ) → fderiv ℝ χ y = 0) := by
  let χ : ContDiffBump (0 : Vec n) :=
    { rIn := 7 / 8
      rOut := 15 / 16
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hχ : ContDiff ℝ ∞ (χ : Vec n → ℝ) := χ.contDiff
  have hsupport : tsupport (χ : Vec n → ℝ) =
      Metric.closedBall (0 : Vec n) (15 / 16) := χ.tsupport_eq
  have hcompact : HasCompactSupport (χ : Vec n → ℝ) := by
    change IsCompact (tsupport (χ : Vec n → ℝ))
    rw [hsupport]
    exact isCompact_closedBall _ _
  have hinside : tsupport (χ : Vec n → ℝ) ⊆ Metric.ball (0 : Vec n) 1 := by
    rw [hsupport]
    intro z hz
    exact Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hz).trans_lt (by norm_num))
  have hone : ∀ z ∈ Metric.ball (0 : Vec n) (7 / 8), χ z = 1 := by
    intro z hz
    exact χ.one_of_mem_closedBall (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz).le)
  refine ⟨χ, hχ, hcompact, hinside, hone, ?_⟩
  intro x hx y hxy
  have hdist : dist y x < (1 / 8 : ℝ) := by
    rw [dist_comm y x, dist_eq_norm]
    exact hxy
  have hy : y ∈ Metric.ball (0 : Vec n) (7 / 8) := by
    apply Metric.mem_ball.mpr
    calc
      dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
      _ < (1 / 8 : ℝ) + 3 / 4 := add_lt_add hdist (Metric.mem_ball.mp hx)
      _ = 7 / 8 := by norm_num
  have hconst : HasFDerivWithinAt (fun _ : Vec n => (1 : ℝ))
      (0 : Vec n →L[ℝ] ℝ) (Metric.ball (0 : Vec n) (7 / 8)) y :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) y).hasFDerivWithinAt
  have hzero : HasFDerivWithinAt (χ : Vec n → ℝ)
      (0 : Vec n →L[ℝ] ℝ) (Metric.ball (0 : Vec n) (7 / 8)) y := by
    refine hconst.congr (fun z hz => ?_) ?_
    · rw [hone z hz]
    · rw [hone y hy]
  have hunique : UniqueDiffWithinAt ℝ (Metric.ball (0 : Vec n) (7 / 8)) y :=
    Metric.isOpen_ball.uniqueDiffWithinAt hy
  calc
    fderiv ℝ (χ : Vec n → ℝ) y =
        fderivWithin ℝ (χ : Vec n → ℝ) (Metric.ball (0 : Vec n) (7 / 8)) y :=
      (fderivWithin_eq_fderiv hunique (hχ.differentiable (by simp) y)).symm
    _ = 0 := hzero.fderivWithin hunique

end Schauder
