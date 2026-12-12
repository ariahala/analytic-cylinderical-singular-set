import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Scalar barriers for the positive angular spectrum near the spine. -/

namespace Schauder

open scoped ContDiff Gradient Laplacian RealInnerProductSpace
open InnerProductSpace TauCeti

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Radial coordinate in the unit direction perpendicular to the spine. -/
def superlinearRadius (e x : V) : ℝ := ⟪e, x⟫_ℝ

/-- Height of the tent over the tangential unit ball. -/
def superlinearTentHeight (e x : V) : ℝ :=
  1 - ‖x - superlinearRadius e x • e‖ ^ 2

/-- The scalar part of the normalized equation in the spine coordinates. -/
def superlinearRadialOperator [FiniteDimensional ℝ V]
    (k : ℝ) (e : V) (φ : V → ℝ) (x : V) : ℝ :=
  (superlinearRadius e x) ^ 2 * Δ φ x +
    fderiv ℝ φ x (((k + 1) * superlinearRadius e x) • e)

/-- The spatial barrier that uses the weaker bound on the radius times the solution. -/
def superlinearTentBarrier (α : ℝ) (e x : V) : ℝ :=
  superlinearRadius e x ^ α * superlinearTentHeight e x ^ (-1 - α)

theorem contDiff_superlinearRadius (e : V) {m : WithTop ℕ∞} :
    ContDiff ℝ m (superlinearRadius e) :=
  (innerSL ℝ e).contDiff

theorem contDiff_superlinearTentHeight (e : V) {m : WithTop ℕ∞} :
    ContDiff ℝ m (superlinearTentHeight e) := by
  unfold superlinearTentHeight
  exact contDiff_const.sub
    ((contDiff_id.sub ((contDiff_superlinearRadius e).smul contDiff_const)).norm_sq ℝ)

theorem contDiffAt_superlinearTentBarrier {α : ℝ} {e x : V}
    (hr : 0 < superlinearRadius e x) (hd : 0 < superlinearTentHeight e x) :
    ContDiffAt ℝ 2 (superlinearTentBarrier α e) x := by
  have hcr : ContDiffAt ℝ 2 (superlinearRadius e) x := (contDiff_superlinearRadius e).contDiffAt
  have hcd : ContDiffAt ℝ 2 (superlinearTentHeight e) x :=
    (contDiff_superlinearTentHeight e).contDiffAt
  exact (hcr.rpow_const_of_ne hr.ne').mul (hcd.rpow_const_of_ne hd.ne')

private theorem fderiv_superlinearRadius (e : V) :
    fderiv ℝ (superlinearRadius e) = fun _ => innerSL ℝ e :=
  funext fun _ => (innerSL ℝ e).fderiv

variable [FiniteDimensional ℝ V]

private theorem laplacian_superlinearRadius (e x : V) :
    Δ (superlinearRadius e) x = 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  dsimp only
  simp only [iteratedFDeriv_two_apply, fderiv_superlinearRadius, fderiv_fun_const, Pi.zero_apply,
    zero_apply, Finset.sum_const_zero]

private theorem gradient_superlinearRadius (e x : V) :
    ∇ (superlinearRadius e) x = e :=
  gradient_inner_const_left e x

private theorem laplacian_fun_rpow {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x)
    (hfx : f x ≠ 0) (p : ℝ) :
    Δ (fun y => f y ^ p) x =
      p * (p - 1) * f x ^ (p - 2) * ‖∇ f x‖ ^ 2 + p * f x ^ (p - 1) * Δ f x := by
  have hp : ContDiffAt ℝ 2 (fun t : ℝ => t ^ p) (f x) :=
    Real.contDiffAt_rpow_const_of_ne hfx
  have h := hp.laplacian_comp hf
  rw [Real.deriv_rpow_const' p, deriv_const_mul_field, Real.deriv_rpow_const,
    show p - 1 - 1 = p - 2 by ring] at h
  simpa only [Function.comp_def, mul_assoc] using h

omit [FiniteDimensional ℝ V] in
private theorem fderiv_fun_rpow_apply {f : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x)
    (hfx : f x ≠ 0) (p : ℝ) (v : V) :
    fderiv ℝ (fun y => f y ^ p) x v =
      (p * f x ^ (p - 1)) * fderiv ℝ f x v := by
  rw [(hf.hasFDerivAt.rpow_const (p := p) (Or.inl hfx)).fderiv]
  rfl

/-- The radial Euler operator acts on each radial power with its indicial multiplier. -/
theorem superlinearRadialOperator_rpow {e x : V} (he : ‖e‖ = 1)
    (hr : 0 < superlinearRadius e x) (k p : ℝ) :
    superlinearRadialOperator k e (fun y => superlinearRadius e y ^ p) x =
      (p * (p + k)) * superlinearRadius e x ^ p := by
  unfold superlinearRadialOperator
  rw [laplacian_fun_rpow (contDiff_superlinearRadius e).contDiffAt hr.ne',
    gradient_superlinearRadius, he, one_pow, laplacian_superlinearRadius, mul_zero, add_zero,
    fderiv_fun_rpow_apply ((contDiff_superlinearRadius e (m := 1)).differentiable
      (by norm_num) x) hr.ne', fderiv_superlinearRadius,
    map_smul, innerSL_apply_apply, real_inner_self_eq_norm_sq, he, one_pow, smul_eq_mul, mul_one,
    Real.rpow_sub hr p 2, Real.rpow_sub_one hr.ne', Real.rpow_two]
  field_simp [hr.ne']
  ring

/-- The decaying radial power used on the lower face of a truncated tent is homogeneous. -/
theorem superlinearRadialOperator_indicial {e x : V} (he : ‖e‖ = 1)
    (hr : 0 < superlinearRadius e x) {k γ gap : ℝ} (hgap : gap = γ * (γ + k)) :
    superlinearRadialOperator k e (fun y => superlinearRadius e y ^ (-(k + γ))) x =
      gap * superlinearRadius e x ^ (-(k + γ)) := by
  rw [superlinearRadialOperator_rpow he hr, hgap]
  ring

omit [FiniteDimensional ℝ V] in
private theorem superlinearTentHeight_eq {e : V} (he : ‖e‖ = 1) :
    superlinearTentHeight e = fun x => 1 - ‖x‖ ^ 2 + superlinearRadius e x ^ 2 := by
  funext x
  unfold superlinearTentHeight
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e x, norm_smul, Real.norm_eq_abs,
    he, mul_one, sq_abs]
  change 1 - (‖x‖ ^ 2 - 2 * (superlinearRadius e x * superlinearRadius e x) +
    superlinearRadius e x ^ 2) = _
  ring

private theorem laplacian_radius_sq (e x : V) (he : ‖e‖ = 1) :
    Δ (fun y => superlinearRadius e y ^ 2) x = 2 := by
  have hr : ContDiffAt ℝ 2 (superlinearRadius e) x := (contDiff_superlinearRadius e).contDiffAt
  simp only [pow_two]
  rw [hr.laplacian_fun_mul hr, laplacian_superlinearRadius, gradient_superlinearRadius,
    real_inner_self_eq_norm_sq, he]
  ring

private theorem laplacian_superlinearTentHeight {e x : V} (he : ‖e‖ = 1) :
    Δ (superlinearTentHeight e) x = 2 - 2 * (Module.finrank ℝ V : ℝ) := by
  have hn : ContDiffAt ℝ 2 (fun y : V => ‖y‖ ^ 2) x := contDiffAt_id.norm_sq ℝ
  have hr : ContDiffAt ℝ 2 (fun y => superlinearRadius e y ^ 2) x :=
    (contDiff_superlinearRadius e).contDiffAt.pow 2
  have hc : ContDiffAt ℝ 2 (fun _ : V => (1 : ℝ)) x := contDiffAt_const
  have hcn : ContDiffAt ℝ 2 ((fun _ : V => (1 : ℝ)) - fun y : V => ‖y‖ ^ 2) x :=
    hc.sub hn
  rw [superlinearTentHeight_eq he]
  change Δ (((fun _ : V => (1 : ℝ)) - (fun y : V => ‖y‖ ^ 2)) +
    (fun y => superlinearRadius e y ^ 2)) x = _
  rw [hcn.laplacian_add hr, hc.laplacian_sub hn, laplacian_const, Pi.zero_apply,
    laplacian_norm_sq, laplacian_radius_sq e x he]
  ring

private theorem gradient_superlinearTentHeight {e x : V} (he : ‖e‖ = 1) :
    ∇ (superlinearTentHeight e) x = (2 : ℝ) • (superlinearRadius e x • e - x) := by
  have hn : DifferentiableAt ℝ (fun y : V => ‖y‖ ^ 2) x :=
    (contDiffAt_id.norm_sq ℝ).differentiableAt (n := 1) one_ne_zero
  have hr : DifferentiableAt ℝ (superlinearRadius e) x := (innerSL ℝ e).differentiableAt
  have hc : DifferentiableAt ℝ (fun _ : V => (1 : ℝ)) x := differentiableAt_const _
  have hcn : DifferentiableAt ℝ (fun y : V => 1 - ‖y‖ ^ 2) x := hc.sub hn
  have hr₂ : DifferentiableAt ℝ (fun y => superlinearRadius e y ^ 2) x := hr.pow 2
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, superlinearTentHeight_eq he, fderiv_fun_add hcn hr₂,
    fderiv_const_sub, fderiv_norm_sq_apply, fderiv_fun_pow 2 hr, fderiv_superlinearRadius]
  simp only [add_apply, neg_apply,
    smul_apply, innerSL_apply_apply, real_inner_smul_left, inner_sub_left,
    Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

private theorem inner_gradient_superlinearTentHeight_radial {e x : V} (he : ‖e‖ = 1) :
    ⟪∇ (superlinearTentHeight e) x, e⟫_ℝ = 0 := by
  rw [gradient_superlinearTentHeight he, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one, real_inner_comm e x]
  change 2 * (superlinearRadius e x - superlinearRadius e x) = 0
  simp only [sub_self, mul_zero]

private theorem gradient_fun_rpow {f : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x)
    (hfx : f x ≠ 0) (p : ℝ) :
    ∇ (fun y => f y ^ p) x = (p * f x ^ (p - 1)) • ∇ f x := by
  apply ext_inner_right ℝ
  intro v
  rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left,
    fderiv_fun_rpow_apply hf hfx]

private theorem laplacian_tent_height_rpow_le {e x : V} (he : ‖e‖ = 1)
    (hd : 0 < superlinearTentHeight e x) {p : ℝ} (hp : 0 ≤ p) :
    Δ (fun y => superlinearTentHeight e y ^ (-p)) x ≤
      (4 * p * (p + 1) + 2 * (Module.finrank ℝ V : ℝ) * p) *
        (superlinearTentHeight e x ^ (-p) / superlinearTentHeight e x ^ 2) := by
  let d := superlinearTentHeight e x
  let m := (Module.finrank ℝ V : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hd₁ : d ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hgrad : ‖∇ (superlinearTentHeight e) x‖ ^ 2 ≤ 4 := by
    rw [gradient_superlinearTentHeight he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
      mul_pow, norm_sub_rev]
    have h := sub_nonneg.mp (show 0 ≤ 1 - ‖x - superlinearRadius e x • e‖ ^ 2 from hd.le)
    nlinarith only [h]
  rw [laplacian_fun_rpow (contDiff_superlinearTentHeight e).contDiffAt hd.ne',
    laplacian_superlinearTentHeight he, ← Real.rpow_two (superlinearTentHeight e x), ← Real.rpow_sub hd]
  change (-p) * (-p - 1) * d ^ (-p - 2) * ‖∇ (superlinearTentHeight e) x‖ ^ 2 +
      (-p) * d ^ (-p - 1) * (2 - 2 * m) ≤
    (4 * p * (p + 1) + 2 * m * p) * d ^ (-p - 2)
  have hd₂ : 0 ≤ d ^ (-p - 2) := Real.rpow_nonneg hd.le _
  have heq : d ^ (-p - 1) = d ^ (-p - 2) * d := by
    rw [← Real.rpow_add_one hd.ne']
    congr 1
    ring
  have h₁ := mul_le_mul_of_nonneg_left hgrad
    (show 0 ≤ p * (p + 1) * d ^ (-p - 2) by positivity)
  have h₂ : (-p) * d ^ (-p - 1) * (2 - 2 * m) ≤ 2 * m * p * d ^ (-p - 2) := by
    calc
      _ ≤ (-p) * d ^ (-p - 1) * (-(2 * m)) :=
        mul_le_mul_of_nonpos_left (by linarith only [])
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (Real.rpow_nonneg hd.le _))
      _ = (2 * m * p * d ^ (-p - 2)) * d := by rw [heq]; ring
      _ ≤ 2 * m * p * d ^ (-p - 2) := mul_le_of_le_one_right (by positivity) hd₁
  rw [show -p * (-p - 1) = p * (p + 1) by ring]
  calc
    _ ≤ (p * (p + 1) * d ^ (-p - 2) * 4) + 2 * m * p * d ^ (-p - 2) :=
      add_le_add h₁ h₂
    _ = _ := by ring


private theorem superlinearRadialOperator_mul {e x : V} (k : ℝ) {f g : V → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hcross : ⟪∇ f x, ∇ g x⟫_ℝ = 0) (hgd : fderiv ℝ g x e = 0) :
    superlinearRadialOperator k e (fun y => f y * g y) x =
      g x * superlinearRadialOperator k e f x +
        superlinearRadius e x ^ 2 * f x * Δ g x := by
  unfold superlinearRadialOperator
  rw [hf.laplacian_fun_mul hg, hcross,
    fderiv_fun_mul (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
  simp only [add_apply, smul_apply, smul_eq_mul, map_smul, hgd, mul_zero, add_zero]
  ring

private theorem superlinearRadialOperator_tent {e x : V} (he : ‖e‖ = 1)
    (hr : 0 < superlinearRadius e x) (hd : 0 < superlinearTentHeight e x) (α k : ℝ) :
    superlinearRadialOperator k e (superlinearTentBarrier α e) x =
      (α * (α + k)) * superlinearTentBarrier α e x +
        superlinearRadius e x ^ 2 * superlinearRadius e x ^ α *
          Δ (fun y => superlinearTentHeight e y ^ (-1 - α)) x := by
  let f (y : V) := superlinearRadius e y ^ α
  let g (y : V) := superlinearTentHeight e y ^ (-1 - α)
  have hcr : ContDiffAt ℝ 2 (superlinearRadius e) x := (contDiff_superlinearRadius e).contDiffAt
  have hcd : ContDiffAt ℝ 2 (superlinearTentHeight e) x :=
    (contDiff_superlinearTentHeight e).contDiffAt
  have hf : ContDiffAt ℝ 2 f x := hcr.rpow_const_of_ne hr.ne'
  have hg : ContDiffAt ℝ 2 g x := hcd.rpow_const_of_ne hd.ne'
  have hr₁ := hcr.differentiableAt (by norm_num)
  have hd₁ := hcd.differentiableAt (by norm_num)
  have hcross : ⟪∇ f x, ∇ g x⟫_ℝ = 0 := by
    change ⟪∇ (fun y => superlinearRadius e y ^ α) x,
      ∇ (fun y => superlinearTentHeight e y ^ (-1 - α)) x⟫_ℝ = 0
    rw [gradient_fun_rpow hr₁ hr.ne', gradient_fun_rpow hd₁ hd.ne', gradient_superlinearRadius,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (∇ (superlinearTentHeight e) x) e,
      inner_gradient_superlinearTentHeight_radial he, mul_zero, mul_zero]
  have hgd : fderiv ℝ g x e = 0 := by
    change fderiv ℝ (fun y => superlinearTentHeight e y ^ (-1 - α)) x e = 0
    rw [fderiv_fun_rpow_apply hd₁ hd.ne', ← inner_gradient_left,
      inner_gradient_superlinearTentHeight_radial he, mul_zero]
  change superlinearRadialOperator k e (fun y => f y * g y) x =
    α * (α + k) * (f x * g x) + superlinearRadius e x ^ 2 * f x * Δ g x
  rw [superlinearRadialOperator_mul k hf hg hcross hgd,
    show superlinearRadialOperator k e f x = α * (α + k) * f x from
      superlinearRadialOperator_rpow he hr k α]
  ring

private theorem tentBarrier_residual_le {r d R D G C a gap : ℝ}
    (hG : G ≤ C * (D / d ^ 2)) (hR : 0 ≤ r ^ 2 * R) :
    a * (R * D) + r ^ 2 * R * G - gap * (R * D) ≤
      (a - gap + C * (r / d) ^ 2) * (R * D) := by
  calc
    _ ≤ a * (R * D) + r ^ 2 * R * (C * (D / d ^ 2)) - gap * (R * D) :=
        sub_le_sub_right (add_le_add_right (mul_le_mul_of_nonneg_left hG hR) _) _
    _ = _ := by rw [div_pow]; ring

private theorem superlinearTentBarrier_le {e x : V} (he : ‖e‖ = 1)
    (hr : 0 < superlinearRadius e x) (hd : 0 < superlinearTentHeight e x)
    (α k gap : ℝ) (hp : 0 ≤ 1 + α) :
    let C := 4 * (1 + α) * (1 + α + 1) + 2 * (Module.finrank ℝ V : ℝ) * (1 + α)
    superlinearRadialOperator k e (superlinearTentBarrier α e) x -
      gap * superlinearTentBarrier α e x ≤
      (α * (α + k) - gap + C * (superlinearRadius e x / superlinearTentHeight e x) ^ 2) *
        superlinearTentBarrier α e x := by
  intro C
  let r := superlinearRadius e x
  let d := superlinearTentHeight e x
  let R : ℝ := r ^ α
  let D : ℝ := d ^ (-1 - α)
  let G : ℝ := Δ (fun y => superlinearTentHeight e y ^ (-1 - α)) x
  have hG : G ≤ C * (D / d ^ 2) := by
    change Δ (fun y => superlinearTentHeight e y ^ (-1 - α)) x ≤ C * (d ^ (-1 - α) / d ^ 2)
    rw [show -1 - α = -(1 + α) by ring]
    exact laplacian_tent_height_rpow_le he hd hp
  have hmul : 0 ≤ r ^ 2 * R := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.le _)
  rw [superlinearRadialOperator_tent he hr hd α k]
  exact tentBarrier_residual_le (r := r) (a := α * (α + k)) (gap := gap) hG hmul

/-- The tent barrier has the indicial radial coefficient plus a correction
controlled by the square of the ratio of the radius to the tent height. -/
theorem exists_superlinearTentBarrier_constant (α : ℝ) (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {e x : V}, ‖e‖ = 1 →
      0 < superlinearRadius e x → 0 < superlinearTentHeight e x → ∀ k gap : ℝ,
      superlinearRadialOperator k e (superlinearTentBarrier α e) x -
        gap * superlinearTentBarrier α e x ≤
        (α * (α + k) - gap + C * (superlinearRadius e x / superlinearTentHeight e x) ^ 2) *
          superlinearTentBarrier α e x := by
  let C := 4 * (1 + α) * (1 + α + 1) + 2 * (Module.finrank ℝ V : ℝ) * (1 + α)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro e x he hr hd k gap
  exact superlinearTentBarrier_le he hr hd α k gap (add_nonneg zero_le_one hα)

end

end Schauder
