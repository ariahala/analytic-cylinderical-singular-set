import Schauder.Basic
import Schauder.PDE.Radial.Coordinates.FlatCartesianChart

namespace Schauder

/-- The radial ray over the open half-cylinder lies in the three-quarter ball. -/
theorem radialRay_halfCylinder_mem_ball_threeQuarters {k n : ℕ} (hk : 2 ≤ k)
    {p : Point n} (hp : p ∈ cylinder n (1 / 2 : ℝ)) :
    (WithLp.toLp 2 (Fin.append
      (Pi.single (⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hk⟩ : Fin k) p.1)
      (WithLp.ofLp p.2)) : Vec (k + n)) ∈ Metric.ball 0 (3 / 4 : ℝ) := by
  let i₀ : Fin k := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hk⟩
  let radial : Vec k := WithLp.toLp 2 (Pi.single i₀ p.1)
  let ray : Vec (k + n) := WithLp.toLp 2 (Fin.append (WithLp.ofLp radial) (WithLp.ofLp p.2))
  let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
  have hfst : (L ray).1 = radial := by
    ext i
    change Fin.append (WithLp.ofLp radial) (WithLp.ofLp p.2) (Fin.castAdd n i) = radial i
    simp only [Fin.append_left]
  have hsnd : (L ray).2 = p.2 := by
    ext j
    change Fin.append (WithLp.ofLp radial) (WithLp.ofLp p.2) (Fin.natAdd k j) = p.2 j
    simp only [Fin.append_right]
  have hradial : ‖radial‖ ^ 2 = p.1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single i₀]
    · change ‖(Pi.single i₀ p.1 : Fin k → ℝ) i₀‖ ^ 2 = p.1 ^ 2
      simp [Pi.single_apply, Real.norm_eq_abs, sq_abs]
    · intro i _ hi
      change ‖(Pi.single i₀ p.1 : Fin k → ℝ) i‖ ^ 2 = 0
      simp [Pi.single_apply, hi, Ne.symm hi]
    · simp
  have hnorm := (finAddEquivProd_volume_and_norm k n).2 ray
  change ‖ray‖ ^ 2 = ‖(L ray).1‖ ^ 2 + ‖(L ray).2‖ ^ 2 at hnorm
  rw [hfst, hsnd, hradial] at hnorm
  have hrmem : p.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) := hp.1
  have hymem : p.2 ∈ Metric.ball (0 : Vec n) (1 / 2 : ℝ) := hp.2
  have hr : p.1 ≤ (1 / 2 : ℝ) := hrmem.2.le
  have hy : ‖p.2‖ ≤ (1 / 2 : ℝ) := le_of_lt (by
    simpa only [Metric.mem_ball, dist_zero_right] using hymem)
  have hrsq : p.1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hr hr hrmem.1.le (by norm_num)
  have hysq : ‖p.2‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hy hy (norm_nonneg _) (by norm_num)
  have hupper : ‖ray‖ ^ 2 ≤ (1 / 2 : ℝ) := by
    rw [hnorm]
    calc
      _ ≤ (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 := add_le_add hrsq hysq
      _ = _ := by norm_num
  change ray ∈ Metric.ball 0 (3 / 4 : ℝ)
  rw [Metric.mem_ball, dist_zero_right]
  apply lt_of_not_ge
  intro h
  have hlower : (9 / 16 : ℝ) ≤ ‖ray‖ ^ 2 := by
    calc
      (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 := by norm_num
      _ ≤ ‖ray‖ ^ 2 := by
        simpa only [pow_two] using mul_le_mul h h (by norm_num) (norm_nonneg ray)
  exact (by norm_num : ¬ (9 / 16 : ℝ) ≤ 1 / 2) (hlower.trans hupper)

end Schauder
