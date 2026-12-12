import Schauder.Estimates.Exceptional.ExceptionalBlowupBounds
import Schauder.Estimates.Superlinear.Interior.SuperlinearInteriorBallEstimate
import Schauder.Estimates.Translation.Trace.GradientSpineTrace

/-! Uniform local value and source bounds on the expanding domains. -/

namespace Schauder

open Filter Metric Set
open scoped NNReal Topology

open private jointDist_le_two_mul_prod_dist
  from Schauder.Estimates.Translation.Trace.GradientSpineTrace

/-- The bounds from the regularized maximum and forcing trace give uniform
local data for applying the annular estimate to the blow-up sequence. -/
theorem exists_exceptional_blowup_local_bounds {n : ℕ} {α : ℝ≥0} {q f : ℕ → Point n → ℝ}
    {p : ℕ → Point n} {ε M : ℕ → ℝ}
    (hp : ∀ j, p j ∈ cylinder n 1) (ha : ∀ j, 0 < ‖q j (p j)‖)
    (hε : ∀ j, 0 < ε j)
    (hmax : ∀ j x, x ∈ cylinder n 1 → exceptionalRegularizedWeight α (ε j) x * ‖q j x‖ ≤
      2 * (exceptionalRegularizedWeight α (ε j) (p j) * ‖q j (p j)‖))
    (hscale : Tendsto (fun j => (p j).1 / exceptionalBoundaryDistance (p j)) atTop (𝓝 0))
    (hforce : Tendsto (fun j => M j * (p j).1 ^ (α : ℝ) / ‖q j (p j)‖) atTop (𝓝 0))
    (hsize : ∀ j x, x ∈ cylinder n 1 → ‖f j x‖ ≤ M j * x.1 ^ (α : ℝ))
    (hholder : ∀ j x, x ∈ cylinder n 1 → ∀ y, y ∈ cylinder n 1 →
      ‖f j x - f j y‖ ≤ M j * jointDist x y ^ (α : ℝ))
    (x : Point n) (hx : 0 < x.1) :
    let u := fun j z => q j (exceptionalBlowupMap (p j) z) / ‖q j (p j)‖
    let g := fun j z => f j (exceptionalBlowupMap (p j) z) / ‖q j (p j)‖
    ∃ A B : ℝ≥0, ∀ᶠ j in atTop,
      MapsTo (exceptionalBlowupMap (p j)) (ball x (x.1 / 8)) (cylinder n 1) ∧
      (∀ z ∈ ball x (x.1 / 8), ‖u j z‖ ≤ A) ∧ HolderBoundOn α (ball x (x.1 / 8)) (g j) B := by
  intro u g
  let S := ball x (x.1 / 8)
  let D := 2 * (x.1 / 8 + dist x (1, 0))
  let A : ℝ≥0 := ⟨2 * (2 : ℝ) ^ (1 + (α : ℝ)) * (max 1 (2 * x.1)) ^ (α : ℝ), by positivity⟩
  let B : ℝ≥0 := ⟨max ((2 * x.1) ^ (α : ℝ)) ((2 : ℝ) ^ (α : ℝ)), by positivity⟩
  have hrad (z : Point n) (hz : z ∈ S) : 0 < z.1 ∧ z.1 ≤ 2 * x.1 := by
    have hdiff : |z.1 - x.1| ≤ dist z x := by
      rw [Prod.dist_eq, Real.dist_eq]
      exact le_max_left _ _
    have hsmall := hdiff.trans_lt (mem_ball.mp hz)
    obtain ⟨hb₁, hb₂⟩ := abs_lt.mp hsmall
    exact ⟨by linarith only [hx, hb₁], by linarith only [hx, hb₂]⟩
  have hD (z : Point n) (hz : z ∈ S) : jointDist z (1, 0) ≤ D := by
    have hb := (dist_triangle z x (1, 0)).trans
      (add_le_add (mem_ball.mp hz).le le_rfl)
    exact (jointDist_le_two_mul_prod_dist z (1, 0)).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  have hmap := eventually_exceptionalBlowupMap_mem_cylinder hp hscale (S := S) (D := D)
    (fun z hz => ⟨(hrad z hz).1, hD z hz⟩)
  have hscaleD : Tendsto (fun j => ((p j).1 / exceptionalBoundaryDistance (p j)) * D) atTop (𝓝 0) := by
    simpa only [zero_mul] using hscale.mul_const D
  refine ⟨A, B, ?_⟩
  filter_upwards [hmap, hscaleD.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    hforce.eventually_le_const one_pos] with j hj hDj hfj
  obtain ⟨hF, hF'⟩ := exceptionalBlowup_source_bounds (ha j) (hp j).1.1 (hsize j) (hholder j)
  refine ⟨hj, ?_, ?_⟩
  · intro z hz
    let y := exceptionalBlowupMap (p j) z
    have hd := exceptionalBoundaryDistance_pos (hp j)
    have hdy := exceptionalBoundaryDistance_pos (hj z hz)
    have hDsmall : (p j).1 * D < exceptionalBoundaryDistance (p j) / 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hd] at hDj
      linarith only [hDj]
    have hDdiff := (exceptionalBoundaryDistance_lipschitz y (p j)).trans_eq
      (by simpa only [exceptionalBlowupMap_unit] using
        jointDist_exceptionalBlowupMap (hp j).1.1.le z (1, 0))
    have hlower := neg_abs_le (exceptionalBoundaryDistance y - exceptionalBoundaryDistance (p j))
    have hnear := mul_le_mul_of_nonneg_left (hD z hz) (hp j).1.1.le
    have hratio : exceptionalBoundaryDistance (p j) / exceptionalBoundaryDistance y ≤ 2 := by
      apply (div_le_iff₀ hdy).mpr
      linarith only [hDsmall, hDdiff, hlower, hnear]
    refine (exceptionalBlowup_profile_bound α.coe_nonneg (hε j) (hp j) (ha j) (hmax j) (hj z hz)).trans ?_
    change 2 * _ * _ ≤ 2 * (2 : ℝ) ^ (1 + (α : ℝ)) * (max 1 (2 * x.1)) ^ (α : ℝ)
    have h₁ := Real.rpow_le_rpow (div_nonneg hd.le hdy.le) hratio (by positivity : 0 ≤ 1 + (α : ℝ))
    have h₂ := Real.rpow_le_rpow (zero_le_one.trans (le_max_left 1 z.1))
      (max_le_max_left 1 (hrad z hz).2) α.coe_nonneg
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂ (by positivity) (by positivity)
  · refine ⟨?_, HolderOnWith.of_dist_le ?_⟩
    · intro z hz
      calc
        ‖g j z‖ ≤ _ := hF z (hrad z hz).1.le (hj z hz)
        _ ≤ z.1 ^ (α : ℝ) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hfj
            (Real.rpow_nonneg (hrad z hz).1.le (α : ℝ))
        _ ≤ (B : ℝ) :=
          (Real.rpow_le_rpow (hrad z hz).1.le (hrad z hz).2 α.coe_nonneg).trans (le_max_left _ _)
    · intro z hz w hw
      rw [dist_eq_norm]
      have h := hF' z w (hj z hz) (hj w hw)
      apply h.trans
      calc
        _ ≤ jointDist z w ^ (α : ℝ) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hfj (by unfold jointDist; positivity)
        _ ≤ (2 * dist z w) ^ (α : ℝ) :=
          Real.rpow_le_rpow (by unfold jointDist; positivity) (jointDist_le_two_mul_prod_dist z w) α.coe_nonneg
        _ ≤ (B : ℝ) * dist z w ^ (α : ℝ) := by
          rw [Real.mul_rpow (by norm_num) dist_nonneg]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)

end Schauder
