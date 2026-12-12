import Schauder.Estimates.Superlinear.Spectral.SuperlinearIndexedEstimate

/-! Recover the geometric Sobolev jets and their spine values from the spectral rows. -/

namespace Schauder

open Filter Metric Set
open scoped ENNReal NNReal Topology

open private rCylGradient_comp_clm rSqCylHessian_comp_clm rCylGradient_component
  rSqCylHessian_component from Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

variable {n : ℕ} {I E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private theorem has_spine_value_piLp {F : Type*} [NormedAddCommGroup F] {m : ℕ}
    {R : ℝ} {y : Vec n} {u : Fin m → Point n → F} {a : Fin m → F}
    (h : ∀ i, has_spine_value R (u i) y (a i)) :
    has_spine_value R (fun p => WithLp.toLp 2 (fun i => u i p)) y (WithLp.toLp 2 a) := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m => F)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr h)

private theorem norm_piLp_two_le_card_mul {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    (x : PiLp 2 (fun _ : Fin m => F)) {B : ℝ} (h : ∀ i, ‖x i‖ ≤ B) : ‖x‖ ≤ m * B := by
  calc
    ‖x‖ ≤ ∑ i, ‖x i‖ := norm_piLp_two_le_sum x
    _ ≤ ∑ _i : Fin m, B := Finset.sum_le_sum fun i _ => h i
    _ = m * B := by simp

private theorem superlinear_row_norm_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ≥0} {R : ℝ} {D M : ℝ≥0} {H : Point n → lp (fun _ : I => ℝ) 2}
    (hsize : ∀ p ∈ cylinder n R, ‖H p‖ ≤ (M : ℝ))
    (hinc : ∀ p ∈ cylinder n R, ∀ z ∈ cylinder n R,
      ‖H p - H z‖ ≤ (M : ℝ) * jointDist p z ^ (α : ℝ))
    (C : lp (fun _ : I => ℝ) 2 →L[ℝ] V) (hC : ∀ x, ‖C x‖ ≤ (D : ℝ) * ‖x‖) :
    (∀ p ∈ cylinder n R, ‖C (H p)‖ ≤ (↑(D * M) : ℝ)) ∧
    (∀ p ∈ cylinder n R, ∀ z ∈ cylinder n R,
      ‖C (H p) - C (H z)‖ ≤ (↑(D * M) : ℝ) * jointDist p z ^ (α : ℝ)) := by
  constructor
  · intro p hp
    exact (hC _).trans
      (mul_le_mul_of_nonneg_left (hsize p hp) D.coe_nonneg)
  · intro p hp z hz
    rw [← map_sub]
    exact (hC _).trans
      (by rw [NNReal.coe_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hinc p hp z hz) D.coe_nonneg)

set_option maxHeartbeats 1300000 in
/-- Pull back the angular, mixed first derivative, and base Hessian rows
through the bounded Sobolev reconstruction maps. -/
theorem superlinearSobolev_pullback (α : ℝ≥0)
    (P : E ≃L[ℝ] lp (fun _ : I => ℝ) 2) (L₁ : E₁ →L[ℝ] E) (L₂ : E₂ →L[ℝ] E)
    (hL₂ : Function.Injective L₂) (eigen : I → ℝ) (heigen : ∀ i, 0 < eigen i)
    (J : E₂ → E → Prop)
    (hJ : ∀ (u : E₂) (v : E), J u v ↔ ∀ i, P v i = eigen i * P (L₂ u) i)
    (R₁ : lp (fun _ : I => ℝ) 2 →L[ℝ] E₁) (R₂ : lp (fun _ : I => ℝ) 2 →L[ℝ] E₂)
    (h₁ : ∀ x i, √(eigen i) * P (L₁ (R₁ x)) i = x i)
    (h₂ : ∀ x i, eigen i * P (L₂ (R₂ x)) i = x i)
    {D M : ℝ≥0} (hR₁ : ∀ x, ‖R₁ x‖ ≤ (D : ℝ) * ‖x‖) (hR₂ : ∀ x, ‖R₂ x‖ ≤ (D : ℝ) * ‖x‖)
    (hP : ‖P.symm.toContinuousLinearMap‖ ≤ D)
    {q f : Point n → E} (hq : ContDiffOn ℝ 2 q (cylinder n 1))
    (F : Vec n → lp (fun _ : I => ℝ) 2)
    (hF : ∀ y ∈ ball (0 : Vec n) 1, has_spine_value 1 (P ∘ f) y (F y))
    (rows : ∀ j : SuperlinearSpineComponent n, ∃ (H : Point n → lp (fun _ : I => ℝ) 2)
        (T : Vec n → lp (fun _ : I => ℝ) 2),
      (∀ p ∈ cylinder n (1 / 2), ∀ i, H p i = superlinearRealPointSpectralTerm j.term eigen (P ∘ q) p i) ∧
      (∀ p ∈ cylinder n (1 / 2), ‖H p‖ ≤ (M : ℝ)) ∧
      (∀ p ∈ cylinder n (1 / 2), ∀ z ∈ cylinder n (1 / 2),
        ‖H p - H z‖ ≤ (M : ℝ) * jointDist p z ^ (α : ℝ)) ∧
      (∀ y ∈ ball (0 : Vec n) (1 / 2), has_spine_value (1 / 2) H y (T y)) ∧
      (∀ y i, T y i = superlinearRealSpineCoefficient eigen F j y i)) :
    let R : ℝ := 1 / 2
    let N : ℝ≥0 := (n + 1 : ℕ)
    ∃ (Q : Point n → E₂) (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => E₁)),
      (∀ p ∈ cylinder n R, L₂ (Q p) = q p) ∧
      (∀ p ∈ cylinder n R, ∀ i : Fin (n + 1), L₁ (G p i) = rCylGradient q p i) ∧
      (cylHolder α R Q + cylHolder α R G + cylHolder α R (rSqCylHessian q) ≤
        ((2 * (1 + N + N * N) * D * M : ℝ≥0) : ℝ≥0∞)) ∧
      (∀ y ∈ ball (0 : Vec n) R, ∃ a b,
        has_spine_value R Q y a ∧ has_spine_value 1 f y b ∧ J a (-b) ∧
          (∀ a', J a' (-b) → a' = a)) ∧
      (∀ y ∈ ball (0 : Vec n) R, has_spine_value R G y 0) ∧
      (∀ y ∈ ball (0 : Vec n) R, has_spine_value R (rSqCylHessian q) y 0) := by
  classical
  intro R N
  choose H T hcoeff hsize hinc htrace hT using rows
  let Q := R₂ ∘ H .angular
  let g (i : Fin (n + 1)) := R₁ ∘ H (.angularGradient i)
  let G (p : Point n) := WithLp.toLp 2 (fun i => g i p)
  let hh (i j : Fin (n + 1)) := P.symm ∘ H (.hessian i j)
  let HH (p : Point n) := WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => hh i j p))
  let B : ℝ≥0 := D * M
  let A := P.toContinuousLinearMap
  have hAt (p : Point n) (hp : p ∈ cylinder n R) : ContDiffAt ℝ 2 q p := by
    apply hq.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ?_)
    exact ⟨⟨hp.1.1, hp.1.2.trans (by norm_num [R])⟩, ball_subset_ball (by norm_num [R]) hp.2⟩
  have hlinj (p : Point n) (hp : p ∈ cylinder n R) (i : Fin (n + 1)) :
      L₁ (G p i) = rCylGradient q p i := by
    apply P.injective
    apply lp.ext
    funext a
    apply mul_left_cancel₀ (Real.sqrt_pos.2 (heigen a)).ne'
    change _ = √(eigen a) * (A (rCylGradient q p i)) a
    rw [← rCylGradient_comp_clm A ((hAt p hp).differentiableAt (by norm_num)), rCylGradient_component]
    change _ = √(eigen a) * ((p.1 • dirDeriv (coordDir n i) (P ∘ q) p :
      lp (fun _ : I => ℝ) 2) a)
    rw [show G p i = R₁ (H (.angularGradient i) p) from rfl, h₁, hcoeff _ p hp a]
    simp only [SuperlinearSpineComponent.term, superlinearRealPointSpectralTerm,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hH (p : Point n) (hp : p ∈ cylinder n R) : HH p = rSqCylHessian q p := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    apply P.injective
    apply lp.ext
    funext a
    change P (P.symm (H (.hessian i j) p)) a = (A (rSqCylHessian q p i j)) a
    rw [P.apply_symm_apply, ← rSqCylHessian_comp_clm A (hAt p hp), rSqCylHessian_component,
      hcoeff _ p hp a]
    rfl
  obtain ⟨hQs, hQinc⟩ := superlinear_row_norm_bounds (hsize .angular) (hinc .angular) R₂ hR₂
  have hGnorm (i : Fin (n + 1)) := superlinear_row_norm_bounds (hsize (.angularGradient i))
    (hinc (.angularGradient i)) R₁ hR₁
  have hHHnorm (i j : Fin (n + 1)) := superlinear_row_norm_bounds (hsize (.hessian i j))
    (hinc (.hessian i j)) P.symm.toContinuousLinearMap (P.symm.toContinuousLinearMap.le_of_opNorm_le hP)
  have hQbound : cylHolder α R Q ≤ ((B + B : ℝ≥0) : ℝ≥0∞) :=
    cylHolder_le_of_pointwise α R Q B B hQs hQinc
  have hGbound : cylHolder α R G ≤ ((N * B + N * B : ℝ≥0) : ℝ≥0∞) := by
    have h := cylHolder_piLp_two_le_of_pointwise α R g (fun _ => B) (fun _ => B)
      (fun i => (hGnorm i).1) (fun i => (hGnorm i).2)
    simpa only [G, N, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hHHbound : cylHolder α R (rSqCylHessian q) ≤ ((N * N * B + N * N * B : ℝ≥0) : ℝ≥0∞) := by
    apply cylHolder_le_of_pointwise α R _ (N * N * B) (N * N * B)
    · intro p hp
      rw [← hH p hp]
      have h := norm_piLp_two_le_card_mul (HH p) (fun i =>
        norm_piLp_two_le_card_mul ((HH p) i) (fun j => (hHHnorm i j).1 p hp))
      simpa only [N, B, NNReal.coe_mul, NNReal.coe_natCast, mul_assoc] using h
    · intro p hp z hz
      rw [← hH p hp, ← hH z hz]
      have h := norm_piLp_two_le_card_mul (HH p - HH z) (fun i =>
        norm_piLp_two_le_card_mul ((HH p - HH z) i) (fun j => (hHHnorm i j).2 p hp z hz))
      simpa only [N, B, NNReal.coe_mul, NNReal.coe_natCast, mul_assoc] using h
  refine ⟨Q, G, ?_, hlinj, ?_, ?_, ?_, ?_⟩
  · intro p hp
    apply P.injective
    apply lp.ext
    funext i
    apply mul_left_cancel₀ (heigen i).ne'
    change eigen i * P (L₂ (R₂ (H .angular p))) i = _
    rw [h₂, hcoeff .angular p hp i]
    rfl
  · have h := add_le_add (add_le_add hQbound hGbound) hHHbound
    apply h.trans_eq
    rw [← ENNReal.coe_add, ← ENNReal.coe_add]
    exact congrArg (fun v : ℝ≥0 => (v : ℝ≥0∞)) (by dsimp only [B]; ring)
  · intro y hy
    let a := R₂ (T .angular y)
    let b := P.symm (F y)
    have hJab : J a (-b) := by
      apply (hJ _ _).2
      intro i
      rw [show a = R₂ (T .angular y) from rfl, h₂, hT]
      simp only [b, map_neg, P.apply_symm_apply, lp.coeFn_neg, Pi.neg_apply, superlinearRealSpineCoefficient]
    refine ⟨a, b, R₂.continuous.continuousAt.tendsto.comp (htrace .angular y hy), ?_, hJab, ?_⟩
    · have hb := P.symm.continuous.continuousAt.tendsto.comp
        (hF y (ball_subset_ball (by norm_num [R]) hy))
      simpa only [has_spine_value, Function.comp_def, P.symm_apply_apply] using hb
    · intro a' ha'
      apply hL₂
      apply P.injective
      apply lp.ext
      funext i
      exact mul_left_cancel₀ (heigen i).ne' (((hJ _ _).1 ha' i).symm.trans ((hJ _ _).1 hJab i))
  · intro y hy
    have hzero (i : Fin (n + 1)) : T (.angularGradient i) y = 0 := by
      apply lp.ext
      funext a
      rw [hT]
      rfl
    change has_spine_value R _ _ (WithLp.toLp 2 (fun _ : Fin (n + 1) => (0 : E₁)))
    apply has_spine_value_piLp
    intro i
    have h := R₁.continuous.continuousAt.tendsto.comp (htrace (.angularGradient i) y hy)
    simpa only [has_spine_value, R, g, hzero, map_zero] using h
  · intro y hy
    have hzero (i j : Fin (n + 1)) : T (.hessian i j) y = 0 := by
      apply lp.ext
      funext a
      rw [hT]
      rfl
    have htraceHH : has_spine_value R HH y 0 := by
      change has_spine_value R _ _ (WithLp.toLp 2 (fun _ : Fin (n + 1) =>
        WithLp.toLp 2 (fun _ : Fin (n + 1) => (0 : E))))
      apply has_spine_value_piLp
      intro i
      apply has_spine_value_piLp
      intro j
      have h := P.symm.continuous.continuousAt.tendsto.comp (htrace (.hessian i j) y hy)
      simpa only [has_spine_value, R, hh, hzero, map_zero] using h
    refine htraceHH.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact hH p hp

end Schauder
