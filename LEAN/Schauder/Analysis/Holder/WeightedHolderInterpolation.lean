import Schauder.Basic

namespace Schauder

private noncomputable def interpolationCylinder (n : ℕ) (m : ℝ) : Set (Point n) :=
  (Set.Ioo 0 1 ∩ Set.Ici m) ×ˢ Metric.ball 0 1

private theorem convex_interpolationCylinder (n : ℕ) (m : ℝ) :
    Convex ℝ (interpolationCylinder n m) :=
  ((convex_Ioo (0 : ℝ) 1).inter (convex_Ici m)).prod (convex_ball (0 : Vec n) 1)

private theorem dist_le_jointDist {n : ℕ} (p q : Point n) :
    dist p q ≤ jointDist p q := by
  change dist p q ≤ |p.1 - q.1| + ‖p.2 - q.2‖
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _))

private theorem interpolation_near_power {α D m : ℝ}
    (hα : α ≤ 1) (hD : 0 < D) (hDm : D ≤ m) :
    m ^ (α - 1) * D ≤ D ^ α := by
  calc
    m ^ (α - 1) * D ≤ D ^ (α - 1) * D :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hD hDm (sub_nonpos.mpr hα)) hD.le
    _ = D ^ (α - 1) * D ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = D ^ α := by rw [← Real.rpow_add hD, sub_add_cancel]

private theorem radial_le_two_mul {a b D : ℝ}
    (hab : |a - b| ≤ D) (hm : min a b ≤ D) : a ≤ 2 * D := by
  have ha : a ≤ min a b + |a - b| := by
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [min_eq_right h]
      linarith only [le_abs_self (a - b)]
  linarith only [ha, hab, hm]

private theorem interpolation_far_power {α D r : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hD : 0 ≤ D)
    (hr : 0 ≤ r) (hrD : r ≤ 2 * D) :
    r ^ α ≤ 2 * D ^ α := by
  have htwo : (2 : ℝ) ^ α ≤ 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα₁)
  calc
    r ^ α ≤ (2 * D) ^ α := Real.rpow_le_rpow hr hrD hα₀
    _ = (2 : ℝ) ^ α * D ^ α := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hD]
    _ ≤ 2 * D ^ α := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hD _)

/-- Radial size and derivative bounds control joint Hölder increments, with
a constant independent of the target normed space. -/
theorem weighted_holder_of_size_deriv {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Point n → E)
    {α A B : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsize : ∀ p ∈ cylinder n 1, ‖u p‖ ≤ A * p.1 ^ α)
    (hderiv : ∀ p ∈ cylinder n 1, ‖fderiv ℝ u p‖ ≤ B * p.1 ^ (α - 1))
    (hdiff : ∀ p ∈ cylinder n 1, DifferentiableAt ℝ u p) :
    ∀ p ∈ cylinder n 1, ∀ q ∈ cylinder n 1,
      ‖u p - u q‖ ≤ (4 * A + B) * jointDist p q ^ α := by
  intro p hp q hq
  by_cases hpq : p = q
  · subst q
    simp only [sub_self, norm_zero, jointDist, abs_zero, add_zero,
      Real.zero_rpow hα₀.ne', mul_zero, le_refl]
  let D := jointDist p q
  let m := min p.1 q.1
  change ‖u p - u q‖ ≤ (4 * A + B) * D ^ α
  have hdist : dist p q ≤ D := dist_le_jointDist p q
  have hD : 0 < D := lt_of_lt_of_le (dist_pos.mpr hpq) hdist
  have hp₀ : 0 < p.1 := hp.1.1
  have hq₀ : 0 < q.1 := hq.1.1
  have hm : 0 < m := lt_min hp₀ hq₀
  by_cases hnear : D ≤ m
  · have hp' : p ∈ interpolationCylinder n m :=
      ⟨⟨hp.1, Set.mem_Ici.mpr (min_le_left p.1 q.1)⟩, hp.2⟩
    have hq' : q ∈ interpolationCylinder n m :=
      ⟨⟨hq.1, Set.mem_Ici.mpr (min_le_right p.1 q.1)⟩, hq.2⟩
    have hsub : ∀ x ∈ interpolationCylinder n m, x ∈ cylinder n 1 :=
      fun _ hx => ⟨hx.1.1, hx.2⟩
    have hdiff' : ∀ x ∈ interpolationCylinder n m, DifferentiableAt ℝ u x :=
      fun x hx => hdiff x (hsub x hx)
    have hderiv' : ∀ x ∈ interpolationCylinder n m,
        ‖fderiv ℝ u x‖ ≤ B * m ^ (α - 1) := by
      intro x hx
      exact (hderiv x (hsub x hx)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hm hx.1.2 (sub_nonpos.mpr hα₁.le)) hB)
    have hconv := convex_interpolationCylinder n m
    have hinc : ‖u p - u q‖ ≤ (B * m ^ (α - 1)) * ‖p - q‖ := by
      apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) <;> assumption
    have hnorm : ‖p - q‖ ≤ D := by rwa [← dist_eq_norm]
    calc
      ‖u p - u q‖ ≤ (B * m ^ (α - 1)) * ‖p - q‖ := hinc
      _ ≤ (B * m ^ (α - 1)) * D :=
        mul_le_mul_of_nonneg_left hnorm (mul_nonneg hB (Real.rpow_nonneg hm.le _))
      _ = B * (m ^ (α - 1) * D) := mul_assoc _ _ _
      _ ≤ B * D ^ α :=
        mul_le_mul_of_nonneg_left (interpolation_near_power hα₁.le hD hnear) hB
      _ ≤ (4 * A + B) * D ^ α :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (mul_nonneg (by norm_num) hA))
          (Real.rpow_nonneg hD.le _)
  · have hmD : m ≤ D := (lt_of_not_ge hnear).le
    have hab : |p.1 - q.1| ≤ D := le_add_of_nonneg_right (norm_nonneg _)
    have hpD : p.1 ≤ 2 * D := radial_le_two_mul hab hmD
    have hqD : q.1 ≤ 2 * D :=
      radial_le_two_mul (a := q.1) (b := p.1)
        (by rw [abs_sub_comm q.1 p.1]; exact hab)
        (by rw [min_comm q.1 p.1]; exact hmD)
    have hpoint (x : Point n) (hx : x ∈ cylinder n 1) (hxD : x.1 ≤ 2 * D) :
        ‖u x‖ ≤ A * (2 * D ^ α) :=
      (hsize x hx).trans (mul_le_mul_of_nonneg_left
        (interpolation_far_power hα₀.le hα₁.le hD.le hx.1.1.le hxD) hA)
    calc
      ‖u p - u q‖ ≤ ‖u p‖ + ‖u q‖ := norm_sub_le _ _
      _ ≤ A * (2 * D ^ α) + A * (2 * D ^ α) :=
        add_le_add (hpoint p hp hpD) (hpoint q hq hqD)
      _ = (4 * A) * D ^ α := by ring
      _ ≤ (4 * A + B) * D ^ α :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (Real.rpow_nonneg hD.le _)

end Schauder
