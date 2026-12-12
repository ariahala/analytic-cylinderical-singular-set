import Schauder.Estimates.Exceptional.ExceptionalAnnularJets
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineJets

/-! Patching scalar annular estimates for the zero-trace source. -/

namespace Schauder

open Metric Set
open scoped ContDiff NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem holder_and_radial_decay_of_annular_bounds {e : V} (he : ‖e‖ = 1)
    {α M : ℝ≥0} (hα : α ≤ 1) {H : V → ℝ}
    (hlocal : ∀ p ∈ superlinearHalfCylinder e,
      let r := superlinearRadius e p
      HolderBoundOn α (ball (0 : V) (1 / 16)) (fun x => H (p + r • x))
        (M * (r ^ (α : ℝ)).toNNReal)) :
    (∀ p ∈ superlinearHalfCylinder e, ‖H p‖ ≤ (M : ℝ) * superlinearRadius e p ^ (α : ℝ)) ∧
      HolderOnWith (33 * M) α H (superlinearHalfCylinder e) := by
  let W := superlinearHalfCylinder e
  let r := superlinearRadius e
  have hsize (p : V) (hp : p ∈ W) : ‖H p‖ ≤ (M : ℝ) * r p ^ (α : ℝ) := by
    simpa only [smul_zero, add_zero, NNReal.coe_mul, Real.coe_toNNReal _
      (Real.rpow_nonneg hp.1.le _)] using
      (hlocal p hp).norm_le 0 (mem_ball_self (by norm_num))
  refine ⟨hsize, HolderOnWith.of_dist_le fun p hp q hq => ?_⟩
  have hnear (x : V) (hx : x ∈ W) (y : V) (_hy : y ∈ W) (hxy : 16 * dist x y < r x) :
      ‖H x - H y‖ ≤ (M : ℝ) * dist x y ^ (α : ℝ) := by
    let t : V := (r x)⁻¹ • (y - x)
    have ht : ‖t‖ = dist x y / r x := by
      rw [show t = (r x)⁻¹ • (y - x) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hx.1.le), ← dist_eq_norm, dist_comm y x,
        div_eq_mul_inv, mul_comm]
    have htS : t ∈ ball (0 : V) (1 / 16) := by
      rw [mem_ball_zero_iff, ht, div_lt_iff₀ hx.1]
      linarith only [hxy]
    have hxt : x + r x • t = y := by
      rw [show t = (r x)⁻¹ • (y - x) from rfl, smul_smul,
        mul_inv_cancel₀ hx.1.ne', one_smul]
      abel
    have hb := (hlocal x hx).holder.dist_le (mem_ball_self (by norm_num)) htS
    rw [smul_zero, add_zero, hxt, dist_eq_norm (H x), dist_zero_left, ht,
      NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg hx.1.le _)] at hb
    refine hb.trans_eq ?_
    rw [Real.div_rpow dist_nonneg hx.1.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hx.1 (α : ℝ))]
  have hrad (x y : V) : |r x - r y| ≤ dist x y := by
    rw [show r x = ⟪e, x⟫_ℝ from rfl, show r y = ⟪e, y⟫_ℝ from rfl,
      ← inner_sub_right, dist_eq_norm]
    simpa only [he, one_mul] using abs_real_inner_le_norm e (x - y)
  rw [dist_eq_norm]
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, show (2 : ℝ) * 16 + 1 = 33 by norm_num] using
    holder_of_radial_scale_bounds H W r dist α hα M 16 M.coe_nonneg (by norm_num)
      (fun _ hx => hx.1.le) hrad hsize hnear p hp q hq

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The zero-trace scalar value estimate implies the two weighted jet
bounds on the half cylinder. The constants depend on the mode parameter
and Hölder exponent, and the value and forcing bounds use the same scale. -/
theorem exists_exceptional_zero_trace_jets_of_value_bound {ι : Type*} [Fintype ι]
    (φ : ContDiffBump (0 : V)) (k : ℕ) (c : ℝ) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) :
    let r := superlinearRadius (e i₀)
    let U := superlinearUnitCylinder (e i₀)
    let W := superlinearHalfCylinder (e i₀)
    ∃ C : ℝ≥0, ∀ {q f : V → ℝ} {M : ℝ≥0},
      ContDiffOn ℝ 2 q U →
      (∀ x ∈ U, r x < 7 / 8 → ‖x - r x • e i₀‖ < 7 / 8 →
        ‖q x‖ ≤ (M : ℝ) * r x ^ (α : ℝ)) →
      (∀ x ∈ U, ‖f x‖ ≤ (M : ℝ) * r x ^ (α : ℝ)) →
      HolderOnWith M α f U →
      (∀ x ∈ U, superlinearRadialOperator (k : ℝ) (e i₀) q x + c * q x = f x) →
      let Bound := fun h : V → ℝ =>
        (∀ p ∈ W, ‖h p‖ ≤ (↑(C * M) : ℝ) * r p ^ (α : ℝ)) ∧ HolderOnWith (C * M) α h W
      Bound q ∧ (∀ i, Bound (fun x => r x * fderiv ℝ q x (e i))) ∧
        (∀ i j, Bound (fun x => r x ^ 2 * fderiv ℝ (fun y => fderiv ℝ q y (e j)) x (e i))) := by
  intro r U W
  let v := e i₀
  have hv : ‖v‖ = 1 := e.orthonormal.norm_eq_one i₀
  obtain ⟨C, hC⟩ := exists_exceptional_annular_weighted_jets φ k c hα₀ hα₁ e i₀
  refine ⟨33 * (4 * C), ?_⟩
  intro q f M hq hValue hf hH heq Bound
  have hlocal (p : V) (hp : p ∈ W) :
      let T := fun x => p + r p • x
      let B := (4 * C) * M * ((r p) ^ (α : ℝ)).toNNReal
      let S := ball (0 : V) (1 / 16)
      HolderBoundOn α S (q ∘ T) B ∧
        (∀ i, HolderBoundOn α S (fun x => r (T x) * fderiv ℝ q (T x) (e i)) B) ∧
        (∀ i j, HolderBoundOn α S
          (fun x => r (T x) ^ 2 * fderiv ℝ (fun y => fderiv ℝ q y (e j)) (T x) (e i)) B) := by
    intro T B S
    let P : ℝ≥0 := ⟨(r p) ^ (α : ℝ), Real.rpow_nonneg hp.1.le _⟩
    have hP : ((r p) ^ (α : ℝ)).toNNReal = P :=
      NNReal.eq (Real.coe_toNNReal _ P.coe_nonneg)
    have hsrc : HolderBoundOn α (ball (0 : V) (1 / 8)) (f ∘ T) (2 * M * P) :=
      holderBoundOn_superlinearSpine_rescale hv rfl hp.1 hp.2.1 hp.2.2 hα₁.le hf hH
    have hdomain (y : V) (hy : y ∈ ball p (r p / 8)) :
        y ∈ U ∧ (7 / 8) * r p ≤ r y ∧ r y ≤ (9 / 8) * r p ∧ ‖y - r y • v‖ ≤ 7 / 8 := by
      let x := (r p)⁻¹ • (y - p)
      have hx : x ∈ ball (0 : V) (1 / 8) := by
        rw [mem_ball_zero_iff]
        dsimp only [x]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.1.le), mul_comm,
          ← div_eq_mul_inv, div_lt_iff₀ hp.1, ← dist_eq_norm]
        change dist y p < (1 / 8) * r p
        rw [show (1 / 8 : ℝ) * r p = r p / 8 by ring]
        exact mem_ball.mp hy
      have hxy : p + r p • x = y := by
        dsimp only [x]
        rw [smul_smul, mul_inv_cancel₀ hp.1.ne', one_smul]
        abel
      have h := superlinearSpine_rescale_geometry (e := v) (p := p) (ρ := r p)
        hv rfl hp.1 hp.2.1 hp.2.2 hx
      change p + r p • x ∈ U ∧ (7 / 8) * r p ≤ r (p + r p • x) ∧
        r (p + r p • x) ≤ (9 / 8) * r p ∧ ‖p + r p • x - r (p + r p • x) • v‖ ≤ 7 / 8 at h
      simpa only [hxy] using h
    have hM (y : V) (hy : y ∈ ball p (r p / 8)) : ‖q y‖ ≤ ↑(2 * M * P) := by
      obtain ⟨hyU, _, hupper, _⟩ := hdomain y hy
      have hypos : 0 < r y := hyU.1
      have hytop : r y < 7 / 8 := by linarith only [hupper, hp.2.1]
      have htangent : ‖y - r y • v‖ < 7 / 8 := by
        have hrad : |r y - r p| ≤ ‖y - p‖ := by
          change |⟪v, y⟫_ℝ - ⟪v, p⟫_ℝ| ≤ _
          rw [← inner_sub_right]
          simpa only [hv, one_mul] using abs_real_inner_le_norm v (y - p)
        have hdiff : ‖y - p‖ < r p / 8 := by
          rwa [← dist_eq_norm, ← mem_ball]
        have he : y - r y • v = ((p - r p • v) + (y - p)) - (r y - r p) • v := by
          rw [sub_smul]
          abel
        rw [he]
        calc
          _ ≤ ‖(p - r p • v) + (y - p)‖ + ‖(r y - r p) • v‖ := norm_sub_le _ _
          _ ≤ ‖p - r p • v‖ + ‖y - p‖ + ‖y - p‖ := by
            apply add_le_add (norm_add_le _ _)
            simpa only [norm_smul, Real.norm_eq_abs, hv, mul_one] using hrad
          _ < _ := by linarith only [hp.2.2, hdiff, hp.2.1]
      have hp' : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
      have hpows : (9 / 8 : ℝ) ^ (α : ℝ) ≤ 2 := by
        calc
          _ ≤ (9 / 8 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp'
          _ ≤ _ := by norm_num [Real.rpow_one]
      calc
        ‖q y‖ ≤ (M : ℝ) * r y ^ (α : ℝ) := hValue y hyU hytop htangent
        _ ≤ (M : ℝ) * ((9 / 8) * r p) ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hypos.le hupper α.coe_nonneg) M.coe_nonneg
        _ = (M : ℝ) * ((9 / 8) ^ (α : ℝ) * r p ^ (α : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hp.1.le]
        _ ≤ (M : ℝ) * (2 * r p ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpows P.coe_nonneg) M.coe_nonneg
        _ = _ := by push_cast; change _ = (2 : ℝ) * M * r p ^ (α : ℝ); ring
    have h := hC p hp.1 (hq.mono fun y hy => (hdomain y hy).1) hM hsrc
      (fun y hy => heq y (hdomain y hy).1)
    have hK : C * (2 * M * P + 2 * M * P) = B := by
      dsimp only [B]
      rw [hP]
      ring
    rw [hK] at h
    exact h
  have hpatch {H : V → ℝ} (hH : ∀ p ∈ W,
      HolderBoundOn α (ball (0 : V) (1 / 16))
        (fun x => H (p + r p • x)) ((4 * C) * M * ((r p) ^ (α : ℝ)).toNNReal)) : Bound H := by
    obtain ⟨hs, hh⟩ := holder_and_radial_decay_of_annular_bounds hv hα₁.le hH
    have heqC : (33 : ℝ≥0) * ((4 * C) * M) = 33 * (4 * C) * M := (mul_assoc _ _ _).symm
    refine ⟨fun p hp => (hs p hp).trans ?_, heqC ▸ hh⟩
    rw [← heqC]
    push_cast
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num))
      (Real.rpow_nonneg hp.1.le _)
  exact ⟨hpatch fun p hp => (hlocal p hp).1, fun i => hpatch fun p hp => (hlocal p hp).2.1 i,
    fun i j => hpatch fun p hp => (hlocal p hp).2.2 i j⟩

end

end Schauder
