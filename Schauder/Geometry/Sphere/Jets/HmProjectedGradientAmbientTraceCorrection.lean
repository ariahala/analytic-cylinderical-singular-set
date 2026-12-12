import Schauder.Geometry.Sphere.Jets.HmProjectedFrameReconstruction
import Schauder.Geometry.Sphere.Polynomials.HmScalarAmbientRadial

namespace Schauder

open scoped BigOperators InnerProductSpace

noncomputable section

/-- The ambient Hessian trace of the radial subtraction contributes minus twice
    the homogeneous degree times the projected gradient. -/
theorem hm_projected_gradient_ambient_trace_correction {d : ℕ}
    (F : Vec 3 → ℝ) (G : Vec 3 → Vec 3)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hhom : ∀ (t : ℝ) (y : Vec 3), F (t • y) = t ^ d * F y)
    (hgrad : ∀ y w : Vec 3, ⟪w, G y⟫_ℝ = (fderiv ℝ F y) w)
    (θ : hmSphere) :
    let v : Fin 3 → Vec 3 := fun a =>
      hmTangentProjection θ (EuclideanSpace.single a 1)
    let W : Vec 3 → Vec 3 := fun y => G y - ⟪G y, y⟫_ℝ • y
    (∑ a : Fin 3, hmTangentProjection θ
      (((fderiv ℝ (fderiv ℝ W) θ.val) (v a)) (v a))) =
      (∑ a : Fin 3, hmTangentProjection θ
        (((fderiv ℝ (fderiv ℝ G) θ.val) (v a)) (v a))) -
      (2 * (d : ℝ)) • hmTangentProjection θ (G θ.val) := by
  intro v W
  have hEuler (y : Vec 3) : ⟪G y, y⟫_ℝ = (d : ℝ) * F y := by
    have hline : HasDerivAt (fun t : ℝ => t • y) y 1 := by
      simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const y
    have hFy : HasFDerivAt F (fderiv ℝ F y) ((1 : ℝ) • y) := by
      simpa only [one_smul] using (hF.differentiable (by norm_num) y).hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => F (t • y)) (fderiv ℝ F y y) 1 :=
      hFy.comp_hasDerivAt 1 hline
    have hpow : HasDerivAt (fun t : ℝ => t ^ d * F y) ((d : ℝ) * F y) 1 := by
      simpa only [Pi.pow_apply, one_pow, mul_one, one_mul] using
        (((hasDerivAt_id' (1 : ℝ)).pow d).mul_const (F y))
    rw [show ⟪G y, y⟫_ℝ = ⟪y, G y⟫_ℝ from real_inner_comm _ _, hgrad y y,
      ← hcomp.deriv, funext (fun t : ℝ => hhom t y), hpow.deriv]
  have hW_eq : W = fun y => G y - (d : ℝ) • (F y • y) := by
    funext y
    change G y - ⟪G y, y⟫_ℝ • y = G y - (d : ℝ) • (F y • y)
    rw [hEuler, smul_smul]
  have hW : ContDiff ℝ 2 W := by
    rw [hW_eq]
    have hradial : ContDiff ℝ 2 (fun y : Vec 3 => F y • y) :=
      hF.smul contDiff_id
    have hdegree : ContDiff ℝ 2 (fun _ : Vec 3 => (d : ℝ)) := contDiff_const
    exact hG.sub (hdegree.smul hradial)
  let P : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := hmTangentProjection θ
      map_add' := by
        intro x y
        simp only [hmTangentProjection, inner_add_left, add_smul]
        abel
      map_smul' := by
        intro c x
        change hmTangentProjection θ (c • x) = c • hmTangentProjection θ x
        simp only [hmTangentProjection, real_inner_smul_left, smul_sub, smul_smul] }
  have hnorm : ‖θ.val‖ = 1 := by
    simpa [hmSphere, dist_eq_norm] using θ.property
  have hθ : ⟪θ.val, θ.val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  have hPθ : P θ.val = 0 := by
    change θ.val - ⟪θ.val, θ.val⟫_ℝ • θ.val = 0
    rw [hθ, one_smul, sub_self]
  have hPv (a : Fin 3) : P (v a) = v a := by
    have horth : ⟪v a, θ.val⟫_ℝ = 0 := by
      change ⟪hmTangentProjection θ (EuclideanSpace.single a 1), θ.val⟫_ℝ = 0
      simp only [hmTangentProjection, inner_sub_left, real_inner_smul_left,
        hθ, mul_one, sub_self]
    change v a - ⟪v a, θ.val⟫_ℝ • θ.val = v a
    rw [horth, zero_smul, sub_zero]
  have hpoint (u : Vec 3) (hu : P u = u) :
      P (fderiv ℝ (fderiv ℝ W) θ.val u u) =
        P (fderiv ℝ (fderiv ℝ G) θ.val u u) -
          (2 * (d : ℝ)) • (⟪u, G θ.val⟫_ℝ • u) := by
    let γ : ℝ → Vec 3 := fun t => θ.val + t • u
    have hγ₀ : γ 0 = θ.val := by simp only [γ, zero_smul, add_zero]
    have hγ' (t : ℝ) : HasDerivAt γ u t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add θ.val
    have hγ₂ : iteratedDeriv 2 γ 0 = 0 := by
      have hvelocity : deriv γ = fun _ => u := funext fun t => (hγ' t).deriv
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      rw [hvelocity, deriv_const]
    have hγ : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul_const u)
    have hdiag (H : Vec 3 → Vec 3) (hH : ContDiff ℝ 2 H) :
        fderiv ℝ (fderiv ℝ H) θ.val u u =
          deriv (deriv (fun t : ℝ => H (γ t))) 0 := by
      have hchain := TauCeti.iteratedDeriv_two_comp
        (hH.contDiffAt : ContDiffAt ℝ 2 H (γ 0)) hγ.contDiffAt
      have hvelocity : deriv γ 0 = u := (hγ' 0).deriv
      simp only [hvelocity, hγ₂, hγ₀, map_zero, zero_add, add_zero] at hchain
      simpa only [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_zero]
        using hchain.symm
    let A : ℝ → Vec 3 := fun t => G (γ t)
    let B : ℝ → ℝ := fun t => F (γ t)
    let C : ℝ → Vec 3 := fun t => W (γ t)
    have hA : ContDiff ℝ 2 A := hG.comp hγ
    have hB : ContDiff ℝ 2 B := hF.comp hγ
    have hA₁ : ContDiff ℝ 1 (deriv A) := by
      have h : ContDiff ℝ (1 + 1) A := by
        rw [one_add_one_eq_two]
        exact hA
      exact (contDiff_succ_iff_deriv.mp h).2.2
    have hB₁ : ContDiff ℝ 1 (deriv B) := by
      have h : ContDiff ℝ (1 + 1) B := by
        rw [one_add_one_eq_two]
        exact hB
      exact (contDiff_succ_iff_deriv.mp h).2.2
    have hC_eq : C = fun t => A t - (d : ℝ) • (B t • γ t) := by
      funext t
      exact congrFun hW_eq (γ t)
    have hC₁ : deriv C = fun t =>
        deriv A t - (d : ℝ) • (deriv B t • γ t + B t • u) := by
      funext t
      rw [hC_eq]
      have ha := (hA.differentiable (by norm_num) t).hasDerivAt
      have hb := (hB.differentiable (by norm_num) t).hasDerivAt
      have hprod : HasDerivAt (fun s => B s • γ s)
          (deriv B t • γ t + B t • u) t := by
        have h := hb.smul (hγ' t)
        change HasDerivAt (fun s : ℝ => B s • γ s) _ t at h
        simpa only [add_comm] using h
      have hscaled := (hasDerivAt_const t (d : ℝ)).smul hprod
      have h := (ha.sub hscaled).deriv
      change deriv (fun s : ℝ => A s - (d : ℝ) • (B s • γ s)) t = _ at h
      simpa only [zero_smul, zero_add, add_zero] using h
    have hC₂ : deriv (deriv C) 0 = deriv (deriv A) 0 - (d : ℝ) •
        ((deriv (deriv B) 0 • γ 0 + deriv B 0 • u) + deriv B 0 • u) := by
      rw [hC₁]
      have ha := (hA₁.differentiable (by norm_num) 0).hasDerivAt
      have hb := (hB₁.differentiable (by norm_num) 0).hasDerivAt
      have hprod : HasDerivAt (fun t => deriv B t • γ t)
          (deriv (deriv B) 0 • γ 0 + deriv B 0 • u) 0 := by
        have h := hb.smul (hγ' 0)
        change HasDerivAt (fun t : ℝ => deriv B t • γ t) _ 0 at h
        simpa only [add_comm] using h
      have hcross := ((hB.differentiable (by norm_num) 0).hasDerivAt).smul_const u
      have hscaled := (hasDerivAt_const (0 : ℝ) (d : ℝ)).smul (hprod.add hcross)
      have h := (ha.sub hscaled).deriv
      change deriv (fun t : ℝ =>
        deriv A t - (d : ℝ) • (deriv B t • γ t + B t • u)) 0 = _ at h
      simpa only [zero_smul, zero_add, add_zero] using h
    have hB₀ : deriv B 0 = ⟪u, G θ.val⟫_ℝ := by
      have hf : HasFDerivAt F (fderiv ℝ F θ.val) (γ 0) := by
        rw [hγ₀]
        exact (hF.differentiable (by norm_num) θ.val).hasFDerivAt
      calc
        deriv B 0 = fderiv ℝ F θ.val u := (hf.comp_hasDerivAt 0 (hγ' 0)).deriv
        _ = ⟪u, G θ.val⟫_ℝ := (hgrad θ.val u).symm
    rw [hdiag W hW, hdiag G hG]
    change P (deriv (deriv C) 0) =
      P (deriv (deriv A) 0) - (2 * (d : ℝ)) • (⟪u, G θ.val⟫_ℝ • u)
    rw [hC₂]
    simp only [hγ₀, hB₀, map_sub, map_add, map_smul, hPθ, hu, smul_zero, zero_add]
    rw [← two_smul ℝ, smul_smul, mul_comm (d : ℝ) 2]
  have hframe : (∑ a : Fin 3, ⟪v a, G θ.val⟫_ℝ • v a) = P (G θ.val) :=
    sum_inner_hmTangentProjection_single_smul θ (G θ.val)
  change (∑ a : Fin 3, P (fderiv ℝ (fderiv ℝ W) θ.val (v a) (v a))) =
    (∑ a : Fin 3, P (fderiv ℝ (fderiv ℝ G) θ.val (v a) (v a))) -
      (2 * (d : ℝ)) • P (G θ.val)
  simp_rw [fun a : Fin 3 => hpoint (v a) (hPv a)]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hframe]

end

end Schauder
