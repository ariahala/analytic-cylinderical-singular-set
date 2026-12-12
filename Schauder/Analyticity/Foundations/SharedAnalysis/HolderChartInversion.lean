import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Real.Sqrt

/-! # Analytic inversion by evaluation in a Banach function space -/

namespace Schauder.Analyticity

open Filter Metric
open scoped ContDiff Topology

variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

private theorem isInvertible_of_two_sided_inverse (D N : A →L[ℝ] A)
    (hl : Function.LeftInverse N D) (hr : Function.RightInverse N D) : D.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hl.injective)
    (LinearMap.range_eq_top.mpr hr.surjective), rfl⟩

/-- A pointwise reciprocal which already belongs to a Banach function space
extends analytically to nearby fields if the multiplication is bounded. -/
theorem exists_analyticAt_pointwise_mul_eq_one {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [Monoid B] (M : A →L[ℝ] A →L[ℝ] A) (one : A)
    (ev : X → A →L[ℝ] B)
    (hev : ∀ u v, (∀ x, ev x u = ev x v) → u = v)
    (hM : ∀ x u v, ev x (M u v) = ev x u * ev x v) (hone : ∀ x, ev x one = 1)
    (a b : A) (hab : ∀ x, ev x a * ev x b = 1) (hba : ∀ x, ev x b * ev x a = 1) :
    ∃ V : A → A, V a = b ∧ AnalyticAt ℝ V a ∧
      ∀ᶠ u in 𝓝 a, ∀ x, ev x u * ev x (V u) = 1 := by
  let F (p : A × A) := M p.1 p.2
  have hF : ContDiffAt ℝ ω F (a, b) := (M.analyticAt_bilinear (a, b)).contDiffAt
  have hFbase : F (a, b) = one := hev _ _ fun x => by simpa only [F, hM, hone] using hab x
  let D := (fderiv ℝ F (a, b)).comp (ContinuousLinearMap.inr ℝ A A)
  have hD : D = M a := by
    have hd := M.hasFDerivAt_of_bilinear
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (a, b))) (hasFDerivAt_snd (𝕜 := ℝ) (p := (a, b)))
    apply ContinuousLinearMap.ext
    intro w
    change (fderiv ℝ (fun p : A × A => M p.1 p.2) (a, b)) (0, w) = _
    simp only [hd.fderiv, add_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', map_zero, zero_apply, add_zero]
  have hi : D.IsInvertible := by
    rw [hD]
    apply isInvertible_of_two_sided_inverse (M a) (M b)
    · intro w
      apply hev
      intro x
      simp only [hM]
      rw [← mul_assoc, hba, one_mul]
    · intro w
      apply hev
      intro x
      simp only [hM]
      rw [← mul_assoc, hab, one_mul]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let V := hF.implicitFunction hn hi
  refine ⟨V, hF.implicitFunction_apply_self hn hi,
    (hF.contDiffAt_implicitFunction hn hi).analyticAt, ?_⟩
  filter_upwards [hF.eventually_apply_implicitFunction hn hi] with u hu
  intro x
  have h := congrArg (ev x) (hu.trans hFbase)
  change ev x (M u (V u)) = ev x one at h
  rw [hM, hone] at h
  exact h

/-- A uniformly positive pointwise inverse square root which already belongs
to the Banach function space extends analytically to nearby fields. -/
theorem exists_analyticAt_pointwiseInvSqrt (M : A →L[ℝ] A →L[ℝ] A) (one : A)
    (ev : X → A →L[ℝ] ℝ)
    (hev : ∀ u v, (∀ x, ev x u = ev x v) → u = v)
    (heBound : ∀ x w, ‖ev x w‖ ≤ ‖w‖)
    (hM : ∀ x u v, ev x (M u v) = ev x u * ev x v) (hone : ∀ x, ev x one = 1)
    (a b : A) {c : ℝ} (hc : 0 < c) (hb : ∀ x, c ≤ ev x b)
    (hab : ∀ x, ev x a * (ev x b * ev x b) = 1) :
    ∃ V : A → A, V a = b ∧ AnalyticAt ℝ V a ∧
      ∀ᶠ u in 𝓝 a, ∀ x, ev x (V u) = (Real.sqrt (ev x u))⁻¹ := by
  let F (p : A × A) := M p.1 (M p.2 p.2)
  let S (p : A × A) := M p.2 p.2
  have hS : AnalyticAt ℝ S (a, b) := by
    exact (M.analyticAt_bilinear (b, b)).comp₂ (f := Prod.snd) (g := Prod.snd)
      (x := (a, b)) analyticAt_snd analyticAt_snd
  have hF : ContDiffAt ℝ ω F (a, b) :=
    ((M.analyticAt_bilinear (a, S (a, b))).comp₂
      (f := Prod.fst) (g := S) analyticAt_fst hS).contDiffAt
  have hFbase : F (a, b) = one := hev _ _ fun x => by simpa only [F, hM, hone] using hab x
  let D := (fderiv ℝ F (a, b)).comp (ContinuousLinearMap.inr ℝ A A)
  have hD (x : X) (w : A) : ev x (D w) = 2 * ev x a * ev x b * ev x w := by
    have hs := M.hasFDerivAt_of_bilinear
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (a, b))) (hasFDerivAt_snd (𝕜 := ℝ) (p := (a, b)))
    have hd := M.hasFDerivAt_of_bilinear (hasFDerivAt_fst (𝕜 := ℝ) (p := (a, b))) hs
    change ev x ((fderiv ℝ (fun p : A × A => M p.1 (M p.2 p.2)) (a, b)) (0, w)) = _
    simp only [hd.fderiv, add_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', map_zero, zero_apply, add_zero, map_add, hM]
    ring
  let N := (1/2 : ℝ) • M b
  have hN (x : X) (w : A) : ev x (N w) = 1 / 2 * ev x b * ev x w := by
    simp only [N, smul_apply, map_smul, smul_eq_mul, hM]
    ring
  have hi : D.IsInvertible := by
    apply isInvertible_of_two_sided_inverse D N
    · intro w
      apply hev
      intro x
      rw [hN, hD]
      calc
        _ = (ev x a * (ev x b * ev x b)) * ev x w := by ring
        _ = _ := by rw [hab, one_mul]
    · intro w
      apply hev
      intro x
      rw [hD, hN]
      calc
        _ = (ev x a * (ev x b * ev x b)) * ev x w := by ring
        _ = _ := by rw [hab, one_mul]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let V := hF.implicitFunction hn hi
  have hVbase : V a = b := hF.implicitFunction_apply_self hn hi
  have hV : AnalyticAt ℝ V a := (hF.contDiffAt_implicitFunction hn hi).analyticAt
  have hnear : ∀ᶠ u in 𝓝 a, dist (V u) b < c := by
    have ht := hV.continuousAt.tendsto
    rw [hVbase] at ht
    exact ht.eventually (Metric.ball_mem_nhds b hc)
  refine ⟨V, hVbase, hV, ?_⟩
  filter_upwards [hnear, hF.eventually_apply_implicitFunction hn hi] with u hu hFu
  intro x
  have hdiff := (heBound x (V u - b)).trans_lt (by rwa [dist_eq_norm] at hu)
  rw [map_sub, Real.norm_eq_abs] at hdiff
  have hpos : 0 < ev x (V u) := by linarith [(abs_lt.mp hdiff).1, hb x]
  have h := congrArg (ev x) (hFu.trans hFbase)
  change ev x (M u (M (V u) (V u))) = ev x one at h
  rw [hM, hM, hone] at h
  have hsq : (ev x (V u))⁻¹ * (ev x (V u))⁻¹ = ev x u := by
    have ha := (eq_div_iff (mul_ne_zero hpos.ne' hpos.ne')).2 h
    rw [ha, one_div, mul_inv_rev]
  have hsqrt : Real.sqrt (ev x u) = (ev x (V u))⁻¹ :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.mpr hpos)).2 hsq
  simpa only [inv_inv] using (congrArg Inv.inv hsqrt).symm

end Schauder.Analyticity
