import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalGeometry
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessChartCores

/-! # Radius and angle of a horizontal point seen on two annuli -/

namespace Schauder.Analyticity

open Metric Set

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The fixed horizontal charts control the height on the full parameter region
of the horizontal witness. -/
theorem norm_horizontalHeight_le_of_chartSmall
    {C : AnnularChartCover A} {h : UnitAnnulusPhysicalBase Γ n → Vec d} {s : ℝ}
    (hh : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (witnessHorizontalDomain C j) h s)
    {p : UnitAnnulusPhysicalBase Γ n} (hp : p ∈ witnessParameterRegion Γ n 2) : ‖h p‖ ≤ s := by
  obtain ⟨t, θ, y⟩ := p
  obtain ⟨j, u, hu, rfl⟩ := C.covers θ
  exact (hh j).2.1 (t, u, y) ⟨hp.1, hu, mem_ball_zero_iff.mpr hp.2⟩

/-- For unit directions, the distance between two cone points controls the
radius difference and the angular distance weighted by the reference radius. -/
theorem conePoint_polar_dist_le (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (φ θ : Γ) :
    dist t r ≤ dist (t • φ.val) (r • θ.val) ∧
      r * dist φ θ ≤ 2 * dist (t • φ.val) (r • θ.val) := by
  have hRad : dist t r ≤ dist (t • φ.val) (r • θ.val) := by
    simpa only [Real.dist_eq, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht,
      Real.norm_of_nonneg hr, hsphere, mul_one, Real.norm_eq_abs] using
      abs_norm_sub_norm_le (t • φ.val) (r • θ.val)
  refine ⟨hRad, ?_⟩
  have hAngle : dist (r • φ.val) (r • θ.val) = r * dist φ θ := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr]
    rfl
  have hAlong : dist (r • φ.val) (t • φ.val) = dist t r := by
    rw [dist_comm t r, Real.dist_eq, dist_eq_norm, ← sub_smul, norm_smul,
      Real.norm_eq_abs, hsphere, mul_one]
  rw [← hAngle]
  have h := dist_triangle (r • φ.val) (t • φ.val) (r • θ.val)
  rw [hAlong] at h
  linarith only [h, hRad]

/-- A point on a second horizontal patch has its radius and angle in the
target uniqueness ball as soon as it represents the source point. The scale
ratio can be any number up to two. The two heights and the displacement of
the centers are measured in their corresponding normalized coordinates. -/
theorem mem_modelBall_of_horizontalGraph_eq
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {u v : UnitAnnulusPhysicalBase Γ n → Vec d} {θ φ : Γ} {z : UnitAnnulusPhysicalRoot Γ}
    {y y' b : Vec n} {a : Vec d} {r t c δ : ℝ}
    (hc : 0 < c) (hc' : c ≤ 2) (hr : 0 ≤ r) (hr' : r ≤ 2)
    (hcr : 1 / 2 ≤ c * r) (ht : 0 ≤ t) (hδ : 0 < δ)
    (hz : z ∈ ball (unitAnnulusPhysicalModel (r, θ, y)) (δ / 64))
    (ha : ‖a‖ ≤ δ / 64) (hu : ‖u (z.1, z.2.1, y)‖ ≤ δ / 64)
    (hv : ‖v (t, φ, y')‖ ≤ δ / 64)
    (hpoint : unitAnnulusHorizontalGraph v (t, φ, y') =
      (a, b) + c • unitAnnulusHorizontalGraph u (z.1, z.2.1, y)) :
    (t, φ, c • z.2.2) ∈ ball (unitAnnulusPhysicalModel (c * r, θ, y')) δ := by
  change max (dist z.1 r) (max (dist z.2.1 θ) (dist z.2.2 0)) < δ/64 at hz
  simp only [max_lt_iff, dist_zero_right] at hz
  let X := z.1 • z.2.1.val + u (z.1, z.2.1, y)
  have hSrc : dist X (r • θ.val) ≤ δ/16 := by
    have h₀ : dist X (z.1 • z.2.1.val) = ‖u (z.1, z.2.1, y)‖ := by
      simp only [X, dist_eq_norm, add_sub_cancel_left]
    have h₁ : dist (z.1 • z.2.1.val) (r • z.2.1.val) = dist z.1 r := by
      rw [Real.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hsphere, mul_one]
    have h₂ : dist (r • z.2.1.val) (r • θ.val) ≤ 2 * (δ/64) := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr]
      exact mul_le_mul hr' hz.2.1.le (norm_nonneg _) (by norm_num)
    have h := dist_triangle4 X (z.1 • z.2.1.val) (r • z.2.1.val) (r • θ.val)
    rw [h₀, h₁] at h
    linarith only [h, hu, hz.1, h₂]
  have heq : t • φ.val + v (t, φ, y') = a + c • X := congrArg Prod.fst hpoint
  have hCone : dist (t • φ.val) ((c*r) • θ.val) ≤ 5*δ/32 := by
    have h₀ : dist (t • φ.val) (a + c • X) = ‖v (t, φ, y')‖ := by
      rw [← heq, dist_comm, dist_eq_norm, add_sub_cancel_left]
    have h₁ : dist (a + c • X) (c • X) = ‖a‖ := by
      rw [dist_eq_norm, add_sub_cancel_right]
    have h₂ : dist (c • X) ((c*r) • θ.val) ≤ 2*(δ/16) := by
      rw [← smul_smul, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_le_mul hc' hSrc (norm_nonneg _) (by norm_num)
    have h := dist_triangle4 (t • φ.val) (a + c • X) (c • X) ((c*r) • θ.val)
    rw [h₀, h₁] at h
    linarith only [h, ha, hv, h₂]
  obtain ⟨hR, hAngle⟩ := conePoint_polar_dist_le hsphere ht (mul_nonneg hc.le hr) φ θ
  change max (dist t (c*r)) (max (dist φ θ) (dist (c • z.2.2) 0)) < δ
  simp only [max_lt_iff, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
  refine ⟨by linarith only [hR, hCone, hδ], ?_, ?_⟩
  · have hHalf := mul_le_mul_of_nonneg_right hcr (dist_nonneg (x := φ) (y := θ))
    linarith only [hAngle, hHalf, hCone, hδ]
  · have h := mul_le_mul hc' hz.2.2.le (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    linarith only [h, hδ]

end Schauder.Analyticity
