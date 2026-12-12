import Schauder.Estimates.Superlinear.Interior.SuperlinearInteriorLocalization
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineDecay

/-! Domain and source estimates on the fixed ball used near the spine. -/

namespace Schauder

open Metric Set
open scoped InnerProductSpace NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem superlinearRadius_rescale (e p x : V) (ρ : ℝ) :
    superlinearRadius e (p + ρ • x) = superlinearRadius e p + ρ * superlinearRadius e x := by
  simp only [superlinearRadius, inner_add_right, real_inner_smul_right]

/-- The outer fixed ball rescales into the unit cylinder, where its radial
coordinate and distance from the tangential boundary are controlled. -/
theorem superlinearSpine_rescale_geometry {e p x : V} {ρ : ℝ}
    (he : ‖e‖ = 1) (hp : superlinearRadius e p = ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    (hpt : ‖p - ρ • e‖ < 1 / 2) (hx : x ∈ ball (0 : V) (1 / 8)) :
    p + ρ • x ∈ superlinearUnitCylinder e ∧
      (7 / 8) * ρ ≤ superlinearRadius e (p + ρ • x) ∧
      superlinearRadius e (p + ρ • x) ≤ (9 / 8) * ρ ∧
      ‖p + ρ • x - superlinearRadius e (p + ρ • x) • e‖ ≤ 7 / 8 := by
  have hxnorm : ‖x‖ < 1 / 8 := mem_ball_zero_iff.mp hx
  have hcoord : |superlinearRadius e x| ≤ ‖x‖ := by
    unfold superlinearRadius
    simpa only [he, one_mul] using abs_real_inner_le_norm e x
  have hcoord' : |superlinearRadius e x| ≤ 1 / 8 := hcoord.trans hxnorm.le
  obtain ⟨hxl, hxr⟩ := abs_le.mp hcoord'
  have hl : (7 / 8) * ρ ≤ superlinearRadius e (p + ρ • x) := by
    rw [superlinearRadius_rescale, hp]
    linarith only [mul_le_mul_of_nonneg_left hxl hρ0.le]
  have hu : superlinearRadius e (p + ρ • x) ≤ (9 / 8) * ρ := by
    rw [superlinearRadius_rescale, hp]
    linarith only [mul_le_mul_of_nonneg_left hxr hρ0.le]
  have htangent (y : V) :
      ‖y - superlinearRadius e y • e‖ ≤ ‖y‖ + |superlinearRadius e y| := by
    simpa only [norm_smul, Real.norm_eq_abs, he, mul_one] using
      norm_sub_le y (superlinearRadius e y • e)
  have hsmall : ‖x - superlinearRadius e x • e‖ ≤ 1 / 4 :=
    (htangent x).trans (by linarith only [hxnorm.le, hcoord'])
  have hsplit : p + ρ • x - superlinearRadius e (p + ρ • x) • e =
      (p - ρ • e) + ρ • (x - superlinearRadius e x • e) := by
    rw [superlinearRadius_rescale, hp, add_smul, smul_sub, mul_smul]
    abel
  have htail : ‖p + ρ • x - superlinearRadius e (p + ρ • x) • e‖ ≤ 7 / 8 := by
    rw [hsplit]
    calc
      _ ≤ ‖p - ρ • e‖ + ‖ρ • (x - superlinearRadius e x • e)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + ρ * (1 / 4) := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]
        exact add_le_add hpt.le (mul_le_mul_of_nonneg_left hsmall hρ0.le)
      _ ≤ _ := by linarith only [hρ1]
  refine ⟨⟨lt_of_lt_of_le (mul_pos (by norm_num) hρ0) hl, ?_, ?_⟩, hl, hu, htail⟩
  · exact hu.trans_lt (by linarith only [hρ1])
  · unfold superlinearTentHeight
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htail 2
    linarith only [hsq]

theorem mapsTo_superlinearSpine_rescale {e p : V} {ρ : ℝ}
    (he : ‖e‖ = 1) (hp : superlinearRadius e p = ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    (hpt : ‖p - ρ • e‖ < 1 / 2) :
    MapsTo (fun x => p + ρ • x) (ball (0 : V) (1 / 8)) (superlinearUnitCylinder e) :=
  fun _ hx => (superlinearSpine_rescale_geometry he hp hρ0 hρ1 hpt hx).1

/-- The rescaled forcing is bounded by its original Hölder constant times
the center radius to the Hölder exponent. -/
theorem holderBoundOn_superlinearSpine_rescale {E : Type*} [NormedAddCommGroup E]
    {e p : V} {ρ : ℝ} {α M : ℝ≥0} {f : V → E}
    (he : ‖e‖ = 1) (hp : superlinearRadius e p = ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    (hpt : ‖p - ρ • e‖ < 1 / 2) (hα : α ≤ 1)
    (hsize : ∀ y ∈ superlinearUnitCylinder e, ‖f y‖ ≤ (M : ℝ) * superlinearRadius e y ^ (α : ℝ))
    (hholder : HolderOnWith M α f (superlinearUnitCylinder e)) :
    HolderBoundOn α (ball (0 : V) (1 / 8)) (fun x => f (p + ρ • x))
      (2 * M * ⟨ρ ^ (α : ℝ), Real.rpow_nonneg hρ0.le _⟩) := by
  let T (x : V) := p + ρ • x
  have hmap := mapsTo_superlinearSpine_rescale he hp hρ0 hρ1 hpt
  have hρpow : 0 ≤ ρ ^ (α : ℝ) := Real.rpow_nonneg hρ0.le _
  have hpower : (9 / 8 : ℝ) ^ (α : ℝ) ≤ 2 := by
    have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα
    calc
      _ ≤ (9 / 8 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα'
      _ ≤ _ := by rw [Real.rpow_one]; norm_num
  refine ⟨fun x hx => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  · have hgeom := superlinearSpine_rescale_geometry he hp hρ0 hρ1 hpt hx
    have hrad : 0 < superlinearRadius e (T x) := hgeom.1.1
    change ‖f (T x)‖ ≤ (2 : ℝ) * M * ρ ^ (α : ℝ)
    calc
      _ ≤ (M : ℝ) * superlinearRadius e (T x) ^ (α : ℝ) := hsize _ hgeom.1
      _ ≤ (M : ℝ) * ((9 / 8) * ρ) ^ (α : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hrad.le hgeom.2.2.1 α.coe_nonneg) M.coe_nonneg
      _ = (M : ℝ) * ((9 / 8 : ℝ) ^ (α : ℝ) * ρ ^ (α : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hρ0.le]
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm 2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower M.coe_nonneg) hρpow
  · have hdist : dist (T x) (T y) = ρ * dist x y := by
      simp only [T, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hρ0.le]
    have hf := hholder.dist_le (hmap hx) (hmap hy)
    change dist (f (T x)) (f (T y)) ≤ (M : ℝ) * dist (T x) (T y) ^ (α : ℝ) at hf
    change dist (f (T x)) (f (T y)) ≤ (2 : ℝ) * M * ρ ^ (α : ℝ) * dist x y ^ (α : ℝ)
    rw [hdist, Real.mul_rpow hρ0.le dist_nonneg, ← mul_assoc] at hf
    refine hf.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left M.coe_nonneg (by norm_num)) hρpow

end Schauder
