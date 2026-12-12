import Schauder.Estimates.Exceptional.ExceptionalBlowupGeometry

/-! Bounds retained by the rescaled profiles and their sources. -/

namespace Schauder

open Filter
open scoped Topology

/-- As the center's radius goes to zero relative to its boundary distance,
the dilated cylinders eventually contain every bounded subset of the positive half-space. -/
theorem eventually_exceptionalBlowupMap_mem_cylinder {n : ℕ} {p : ℕ → Point n}
    (hp : ∀ j, p j ∈ cylinder n 1)
    (hscale : Tendsto (fun j => (p j).1 / exceptionalBoundaryDistance (p j)) atTop (𝓝 0))
    {S : Set (Point n)} {D : ℝ} (hS : ∀ x ∈ S, 0 < x.1 ∧ jointDist x (1, 0) ≤ D) :
    ∀ᶠ j in atTop, ∀ x ∈ S, exceptionalBlowupMap (p j) x ∈ cylinder n 1 := by
  have hD : Tendsto (fun j => ((p j).1 / exceptionalBoundaryDistance (p j)) * D) atTop (𝓝 0) := by
    simpa only [zero_mul] using hscale.mul_const D
  filter_upwards [hD.eventually_lt_const one_pos] with j hj x hx
  have hd := exceptionalBoundaryDistance_pos (hp j)
  have hr := (hp j).1.1
  have hsmall : (p j).1 * D < exceptionalBoundaryDistance (p j) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd, one_mul] at hj
    exact hj
  exact (exceptionalBlowupMap_mem_cylinder (hp j) (hS x hx).1
    ((mul_le_mul_of_nonneg_left (hS x hx).2 hr.le).trans_lt hsmall)).1

/-- In the rescaled coordinates the normalized boundary distance tends to
one at each fixed point. -/
theorem tendsto_exceptionalBlowup_boundary_ratio {n : ℕ} {p : ℕ → Point n}
    (hp : ∀ j, p j ∈ cylinder n 1)
    (hscale : Tendsto (fun j => (p j).1 / exceptionalBoundaryDistance (p j)) atTop (𝓝 0))
    (x : Point n) :
    Tendsto (fun j => exceptionalBoundaryDistance (p j) /
      exceptionalBoundaryDistance (exceptionalBlowupMap (p j) x)) atTop (𝓝 1) := by
  let D (j : ℕ) := exceptionalBoundaryDistance (p j)
  let D' (j : ℕ) := exceptionalBoundaryDistance (exceptionalBlowupMap (p j) x)
  have hD (j : ℕ) : 0 < D j := exceptionalBoundaryDistance_pos (hp j)
  have hpos (j : ℕ) : 0 < (p j).1 := (hp j).1.1
  have hbound (j : ℕ) :
      ‖D' j / D j - 1‖ ≤ ((p j).1 / D j) * jointDist x (1, 0) := by
    have hj : jointDist (exceptionalBlowupMap (p j) x) (p j) = (p j).1 * jointDist x (1, 0) := by
      simpa only [exceptionalBlowupMap_unit] using jointDist_exceptionalBlowupMap (hpos j).le x (1, 0)
    have hdiff : |D' j - D j| ≤ (p j).1 * jointDist x (1, 0) :=
      (exceptionalBoundaryDistance_lipschitz _ _).trans_eq hj
    have hz : D' j / D j - 1 = (D' j - D j) / D j := by
      rw [sub_div, div_self (hD j).ne']
    rw [Real.norm_eq_abs, hz, abs_div, abs_of_pos (hD j), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hdiff (hD j).le
  have hu : Tendsto (fun j => ((p j).1 / D j) * jointDist x (1, 0)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hscale.mul_const (jointDist x (1, 0))
  have hv : Tendsto (fun j => D' j / D j - 1) atTop (𝓝 0) :=
    squeeze_zero_norm hbound hu
  have hratio : Tendsto (fun j => D' j / D j) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hv.add_const 1
  simpa only [inv_div, inv_one] using hratio.inv₀ one_ne_zero

/-- The almost-maximum property controls the divided profile on its rescaled
domain. The radial factor is independent of the regularization parameter. -/
theorem exceptionalBlowup_profile_bound {n : ℕ} {α ε : ℝ} {p x : Point n}
    {q : Point n → ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hp : p ∈ cylinder n 1) (ha : 0 < ‖q p‖)
    (hmax : ∀ y ∈ cylinder n 1, exceptionalRegularizedWeight α ε y * ‖q y‖ ≤
      2 * (exceptionalRegularizedWeight α ε p * ‖q p‖))
    (hx : exceptionalBlowupMap p x ∈ cylinder n 1) :
    ‖q (exceptionalBlowupMap p x) / ‖q p‖‖ ≤
      2 * (exceptionalBoundaryDistance p / exceptionalBoundaryDistance (exceptionalBlowupMap p x)) ^
        (1 + α) * (max 1 x.1) ^ α := by
  let y := exceptionalBlowupMap p x
  let W := exceptionalRegularizedWeight (n := n) α ε
  have hdp := exceptionalBoundaryDistance_pos hp
  have hdy := exceptionalBoundaryDistance_pos hx
  have hr := hp.1.1
  have hy := hx.1.1
  have hpy : 0 < p.1 + ε := add_pos hr hε
  have hyy : 0 < y.1 + ε := add_pos hy hε
  have hW : 0 < W y := by
    change 0 < exceptionalBoundaryDistance y ^ (1 + α) / (y.1 + ε) ^ α
    positivity
  have hratio : (y.1 + ε) / (p.1 + ε) ≤ max 1 x.1 :=
    exceptionalBlowup_radial_ratio hr hε
  rw [norm_div, norm_norm]
  change ‖q y‖ / ‖q p‖ ≤ _
  calc
    _ ≤ 2 * (W p / W y) := by
      apply (div_le_iff₀ ha).mpr
      have h := (le_div_iff₀ hW).mpr (show ‖q y‖ * W y ≤ 2 * (W p * ‖q p‖) by
        simpa only [mul_comm ‖q y‖] using hmax y hx)
      convert h using 1
      ring
    _ = 2 * (exceptionalBoundaryDistance p / exceptionalBoundaryDistance y) ^ (1 + α) *
        ((y.1 + ε) / (p.1 + ε)) ^ α := by
      dsimp only [W, exceptionalRegularizedWeight]
      rw [Real.div_rpow hdp.le hdy.le, Real.div_rpow hyy.le hpy.le]
      rw [div_div_div_comm, div_div_eq_mul_div, mul_div_assoc, mul_assoc]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hyy.le hpy.le) hratio hα) (by positivity)

/-- Both parts of the rescaled forcing norm carry the factor
`M * r ^ α / a`, where `a` is the selected amplitude. -/
theorem exceptionalBlowup_source_bounds {n : ℕ} {α M a : ℝ} {p : Point n}
    {f : Point n → ℝ} (ha : 0 < a) (hr : 0 < p.1)
    (hsize : ∀ y ∈ cylinder n 1, ‖f y‖ ≤ M * y.1 ^ α)
    (hholder : ∀ y ∈ cylinder n 1, ∀ z ∈ cylinder n 1,
      ‖f y - f z‖ ≤ M * jointDist y z ^ α) :
    let g := fun x => f (exceptionalBlowupMap p x) / a
    (∀ x, 0 ≤ x.1 → exceptionalBlowupMap p x ∈ cylinder n 1 →
      ‖g x‖ ≤ (M * p.1 ^ α / a) * x.1 ^ α) ∧
    (∀ x y, exceptionalBlowupMap p x ∈ cylinder n 1 → exceptionalBlowupMap p y ∈ cylinder n 1 →
      ‖g x - g y‖ ≤ (M * p.1 ^ α / a) * jointDist x y ^ α) := by
  intro g
  constructor
  · intro x hx hx'
    change ‖f (exceptionalBlowupMap p x) / a‖ ≤ _
    rw [norm_div, Real.norm_of_nonneg ha.le]
    calc
      _ ≤ M * (p.1 * x.1) ^ α / a :=
        div_le_div_of_nonneg_right (hsize _ hx') ha.le
      _ = _ := by rw [Real.mul_rpow hr.le hx]; ring
  · intro x y hx hy
    change ‖f (exceptionalBlowupMap p x) / a - f (exceptionalBlowupMap p y) / a‖ ≤ _
    rw [← sub_div, norm_div, Real.norm_of_nonneg ha.le]
    calc
      _ ≤ M * jointDist (exceptionalBlowupMap p x) (exceptionalBlowupMap p y) ^ α / a :=
        div_le_div_of_nonneg_right (hholder _ hx _ hy) ha.le
      _ = _ := by
        rw [jointDist_exceptionalBlowupMap hr.le, Real.mul_rpow hr.le (by unfold jointDist; positivity)]
        ring

end Schauder
