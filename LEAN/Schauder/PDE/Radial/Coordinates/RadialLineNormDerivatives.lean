import Schauder.PDE.Radial.Flux.RadialFluxCoordinateDivergence

namespace Schauder

open Filter
open scoped RealInnerProductSpace Topology

/-- The first and second derivatives of the norm along a line through a nonzero point. -/
theorem radialLine_norm_derivatives
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x e : E) (hx : x ≠ 0) :
    let ρ : ℝ → ℝ := fun t => ‖x + t • e‖
    let a : ℝ := ⟪x, e⟫ / ‖x‖
    HasDerivAt ρ a 0 ∧ HasDerivAt (deriv ρ) ((‖e‖ ^ 2 - a ^ 2) / ‖x‖) 0 := by
  let ρ : ℝ → ℝ := fun t => ‖x + t • e‖
  let a : ℝ := ⟪x, e⟫ / ‖x‖
  change HasDerivAt ρ a 0 ∧ HasDerivAt (deriv ρ) ((‖e‖ ^ 2 - a ^ 2) / ‖x‖) 0
  let Q : ℝ → ℝ := fun t => ‖x‖ ^ 2 + (2 * ⟪x, e⟫) * t + ‖e‖ ^ 2 * t ^ 2
  let N : ℝ → ℝ := fun t => ⟪x, e⟫ + t * ‖e‖ ^ 2
  have hQeq (t : ℝ) : Q t = ρ t ^ 2 := by
    change Q t = ‖x + t • e‖ ^ 2
    rw [← real_inner_self_eq_norm_sq]
    simp only [Q, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm e x, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hroot : Real.sqrt ∘ Q = ρ := by
    funext t
    change Real.sqrt (Q t) = ρ t
    rw [hQeq t]
    exact Real.sqrt_sq (norm_nonneg _)
  have hQ (t : ℝ) : HasDerivAt Q (2 * N t) t := by
    have h := ((hasDerivAt_const t (‖x‖ ^ 2)).add
      ((hasDerivAt_id t).const_mul (2 * ⟪x, e⟫))).add
      (((hasDerivAt_id t).pow 2).const_mul (‖e‖ ^ 2))
    change HasDerivAt Q _ t at h
    convert h using 1 <;> norm_num [N] <;> ring
  have hρ (t : ℝ) (ht : 0 < ρ t) : HasDerivAt ρ (N t / ρ t) t := by
    have hne : Q t ≠ 0 := by
      rw [hQeq t]
      exact pow_ne_zero 2 ht.ne'
    have h := (Real.hasDerivAt_sqrt hne).comp t (hQ t)
    have hroot_t : Real.sqrt (Q t) = ρ t := congrFun hroot t
    rw [hroot, hroot_t] at h
    have hcoeff : (1 / (2 * ρ t)) * (2 * N t) = N t / ρ t := by
      field_simp [ht.ne'] <;> ring
    rw [hcoeff] at h
    exact h
  have hzero : ρ 0 = ‖x‖ := by
    simp only [ρ, zero_smul, add_zero]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpos : 0 < ρ 0 := hzero.symm ▸ hnorm
  have hcont : Continuous ρ :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ρ t :=
    hcont.continuousAt.eventually (lt_mem_nhds hpos)
  have hNzero : N 0 = ⟪x, e⟫ := by
    simp only [N, zero_mul, add_zero]
  have hfirst : HasDerivAt ρ a 0 := by
    simpa only [hNzero, hzero, a] using hρ 0 hpos
  refine ⟨hfirst, ?_⟩
  have hN : HasDerivAt N (‖e‖ ^ 2) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (⟪x, e⟫)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (‖e‖ ^ 2))
    change HasDerivAt N _ 0 at h
    simpa only [one_mul, zero_add] using h
  have hquot := hN.div hfirst hpos.ne'
  have hcoeff :
      (‖e‖ ^ 2 * ρ 0 - N 0 * a) / ρ 0 ^ 2 = (‖e‖ ^ 2 - a ^ 2) / ‖x‖ := by
    rw [hzero, hNzero]
    dsimp only [a]
    field_simp [hnorm.ne'] <;> ring
  rw [hcoeff] at hquot
  apply hquot.congr_of_eventuallyEq
  filter_upwards [hnear] with t ht
  exact (hρ t ht).deriv

end Schauder
