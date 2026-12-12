import Schauder.Geometry.Sphere.Polynomials.HmScalarHarmonicDensity
import Schauder.HarmonicMapFixedEstimate

namespace Schauder

open scoped BigOperators InnerProductSpace

noncomputable section

theorem hm_exists_uniform_approx_projected_polynomial
    (u : hmSphere → Vec 3) (hu : Continuous u)
    (htan : ∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Fin 3 → MvPolynomial (Fin 3) ℝ,
      ∀ θ : hmSphere,
        ‖hmTangentProjection θ
            (WithLp.toLp 2 (fun a : Fin 3 => MvPolynomial.eval θ.val (p a))) - u θ‖ < ε := by
  let eval := (MvPolynomial.sphereEval (σ := Fin 3)).toLinearMap
  -- In the range of `eval`, a finite linear combination is represented
  -- by the same sum of scalar multiples of the polynomial preimages.
  have hspan :
      (⨆ d : ℕ, LinearMap.range (MvPolynomial.harmonicSphereRestriction (Fin 3) d)) ≤
        LinearMap.range eval := by
    refine iSup_le fun d => ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨p.val, (MvPolynomial.harmonicSphereRestriction_coe _ _).symm⟩
  let f (a : Fin 3) : C(Metric.sphere (0 : Vec 3) 1, ℝ) :=
    ⟨fun θ => u θ a, by
      have hc : Continuous (fun x : Vec 3 => x a) := by
        first
        | apply PiLp.continuous_apply
        | exact (EuclideanSpace.proj a).continuous
        | fun_prop
      exact hc.comp hu⟩
  have happrox (a : Fin 3) :
      ∃ p : MvPolynomial (Fin 3) ℝ, ‖MvPolynomial.sphereEval p - f a‖ < ε / 4 := by
    obtain ⟨g, hball, hg⟩ := Metric.dense_iff.mp dense_harmonic_sphere_restrictions
      (f a) (ε / 4) (by positivity)
    obtain ⟨p, hp⟩ := hspan hg
    change MvPolynomial.sphereEval p = g at hp
    refine ⟨p, ?_⟩
    rw [hp, ← dist_eq_norm]
    exact Metric.mem_ball.mp hball
  choose p hp using happrox
  have hpoint (θ : hmSphere) (a : Fin 3) :
      ‖MvPolynomial.eval θ.val (p a) - u θ a‖ < ε / 4 := by
    let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := θ
    have hle := ContinuousMap.norm_coe_le_norm (MvPolynomial.sphereEval (p a) - f a) x
    change ‖MvPolynomial.sphereEval (p a) x - u θ a‖ ≤
      ‖MvPolynomial.sphereEval (p a) - f a‖ at hle
    change ‖MvPolynomial.eval x.val (p a) - u θ a‖ < ε / 4
    simpa only [MvPolynomial.sphereEval_apply] using hle.trans_lt (hp a)
  have hcontract (θ : hmSphere) (w : Vec 3) :
      ‖hmTangentProjection θ w‖ ≤ ‖w‖ := by
    have hθ : θ.val ∈ Metric.sphere (0 : Vec 3) 1 := θ.property
    have hunit : ‖θ.val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp hθ
    have hself : ⟪θ.val, θ.val⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hunit, one_pow]
    let c : ℝ := ⟪w, θ.val⟫_ℝ
    have hwθ : ⟪w, θ.val⟫_ℝ = c := rfl
    have hθw : ⟪θ.val, w⟫_ℝ = c := by rw [real_inner_comm, hwθ]
    have hsq : ‖hmTangentProjection θ w‖ ^ 2 = ‖w‖ ^ 2 - c ^ 2 := by
      change ‖w - c • θ.val‖ ^ 2 = ‖w‖ ^ 2 - c ^ 2
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hwθ, hθw, hself]
      ring
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hsq]
    exact sub_le_self _ (sq_nonneg c)
  refine ⟨p, fun θ => ?_⟩
  let v : Vec 3 := WithLp.toLp 2 (fun a : Fin 3 => MvPolynomial.eval θ.val (p a))
  let w : Vec 3 := v - u θ
  have hw (a : Fin 3) : ‖w a‖ < ε / 4 := hpoint θ a
  have hsq : ‖w‖ ^ 2 = ∑ a : Fin 3, ‖w a‖ ^ 2 := by
    first
    | simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq w
    | rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg ‖w a‖)]
  have hsum : ‖w‖ ≤ ∑ a : Fin 3, ‖w a‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun a _ => norm_nonneg (w a))).mp
    rw [hsq, Fin.sum_univ_three, Fin.sum_univ_three]
    nlinarith only [mul_nonneg (norm_nonneg (w 0)) (norm_nonneg (w 1)),
      mul_nonneg (norm_nonneg (w 0)) (norm_nonneg (w 2)),
      mul_nonneg (norm_nonneg (w 1)) (norm_nonneg (w 2))]
  have hsmall : ‖w‖ < ε := hsum.trans_lt (by
    rw [Fin.sum_univ_three]
    linarith only [hw 0, hw 1, hw 2, hε])
  have hfix : hmTangentProjection θ (u θ) = u θ := by
    simp only [hmTangentProjection, htan θ, zero_smul, sub_zero]
  have hdiff : hmTangentProjection θ v - u θ = hmTangentProjection θ w := by
    calc
      _ = hmTangentProjection θ v - hmTangentProjection θ (u θ) := by rw [hfix]
      _ = hmTangentProjection θ w := by
        simp only [w, hmTangentProjection, inner_sub_left, sub_smul]
        abel
  change ‖hmTangentProjection θ v - u θ‖ < ε
  rw [hdiff]
  exact (hcontract θ w).trans_lt hsmall

end

end Schauder
