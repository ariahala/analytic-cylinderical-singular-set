import Schauder.Geometry.Link.Spectral.LinkJacobiResolventCore
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! A continuous coercive extension of the smooth Jacobi pairing. -/

namespace Schauder

open scoped InnerProductSpace

variable {D X : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem norm_form_apply_le_of_diagonal (j : D →ₗ[ℝ] X)
    (B : D →ₗ[ℝ] X →L[ℝ] ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hS : ∀ u v, B u (j v) = B v (j u))
    (hlo : ∀ u, ‖j u‖ ^ 2 ≤ B u (j u))
    (hhi : ∀ u, B u (j u) ≤ s * ‖j u‖ ^ 2)
    (u v : D) : ‖B u (j v)‖ ≤ s * ‖j u‖ * ‖j v‖ := by
  by_cases hzero : j v = 0
  · rw [hzero, map_zero, norm_zero, norm_zero, mul_zero]
  have hv : 0 < B v (j v) := (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hzero)).trans_le (hlo v)
  have hu : 0 ≤ B u (j u) := (sq_nonneg _).trans (hlo u)
  have hdisc : (B u (j v)) ^ 2 ≤ B u (j u) * B v (j v) := by
    let z := B v (j v) • u - B u (j v) • v
    have hz : 0 ≤ B z (j z) := (sq_nonneg _).trans (hlo z)
    have heq : B z (j z) = B v (j v) * (B u (j u) * B v (j v) - (B u (j v)) ^ 2) := by
      simp only [z, map_sub, map_smul, sub_apply, smul_apply,
        smul_eq_mul]
      rw [hS v u]
      ring
    rw [heq] at hz
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hz hv)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Real.norm_eq_abs, sq_abs]
  refine hdisc.trans ?_
  calc
    B u (j u) * B v (j v) ≤ (s * ‖j u‖ ^ 2) * (s * ‖j v‖ ^ 2) :=
      mul_le_mul (hhi u) (hhi v) hv.le (by positivity)
    _ = (s * ‖j u‖ * ‖j v‖) ^ 2 := by ring

private theorem exists_coercive_form_extension (j : D →ₗ[ℝ] X) (hj : DenseRange j)
    (B : D →ₗ[ℝ] X →L[ℝ] ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hS : ∀ u v, B u (j v) = B v (j u))
    (hlo : ∀ u, ‖j u‖ ^ 2 ≤ B u (j u))
    (hhi : ∀ u, B u (j u) ≤ s * ‖j u‖ ^ 2) :
    ∃ Q : X →L[ℝ] X →L[ℝ] ℝ, (∀ u v, Q u v = Q v u) ∧
      (∀ u, ‖u‖ ^ 2 ≤ Q u u) ∧ ∀ u, Q (j u) = B u := by
  have hB (u : D) : ‖B u‖ ≤ s * ‖j u‖ := by
    refine (B u).opNorm_le_bound (by positivity) fun v => ?_
    refine hj.induction_on v (isClosed_le (B u).continuous.norm (by fun_prop)) fun w => ?_
    exact norm_form_apply_le_of_diagonal j B s hs hS hlo hhi u w
  let Q := B.extendOfNorm j
  have hQ (u : D) : Q (j u) = B u := LinearMap.extendOfNorm_eq hj ⟨s, hB⟩ u
  refine ⟨Q, ?_, ?_, hQ⟩
  · intro u v
    refine hj.induction_on₂ ?_ (fun x y => ?_) u v
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [hQ, hQ, hS]
  · intro u
    refine hj.induction_on u (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
    rw [hQ]
    exact hlo v

/-- The form at a positive shift, extended to all first-order jets. -/
theorem exists_coercive_shiftedJacobi_form {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ (shift : ℝ) (Q : LinkSobolev A 1 →L[ℝ] LinkSobolev A 1 →L[ℝ] ℝ),
      1 ≤ shift ∧ IsCoercive Q ∧ (∀ u v, Q u v = Q v u) ∧
      ∀ u : shiftedJacobiSmoothCore A hsphere shift,
        Q (shiftedJacobiCoreDomain A hsphere shift u) = shiftedJacobiCoreForm A hsphere shift u := by
  obtain ⟨shift, hs, hdiag⟩ := exists_shift_shiftedJacobiCoreForm_diagonal A hsphere
  obtain ⟨Q, hS, hlo, hQ⟩ := exists_coercive_form_extension
    (shiftedJacobiCoreDomain A hsphere shift).toLinearMap (denseRange_shiftedJacobiCoreDomain A hsphere shift)
    (shiftedJacobiCoreForm A hsphere shift).toLinearMap shift (zero_le_one.trans hs)
    (shiftedJacobiCoreForm_symm A hsphere shift) (fun u => (hdiag u).1) (fun u => (hdiag u).2)
  exact ⟨shift, Q, hs, ⟨1, zero_lt_one, fun u => by simpa [pow_two] using hlo u⟩, hS, hQ⟩

end Schauder
