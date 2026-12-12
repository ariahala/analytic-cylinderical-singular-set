import Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumLaplacian

namespace Schauder

open MvPolynomial

noncomputable section

private theorem hm_polynomial_hasFDerivAt_coordinates
    (P : MvPolynomial (Fin 3) ℝ) (x : Vec 3) :
    ∃ D : Vec 3 →L[ℝ] ℝ,
      HasFDerivAt (fun y : Vec 3 => MvPolynomial.eval (fun b => y b) P) D x ∧
        ∀ a : Fin 3, D (EuclideanSpace.single a 1) =
          MvPolynomial.eval (fun b => x b) (pderiv a P) := by
  induction P using MvPolynomial.induction_on
  next c =>
    refine ⟨0, ?_, ?_⟩
    · have hc : HasFDerivAt (fun _ : Vec 3 => c) (0 : Vec 3 →L[ℝ] ℝ) x :=
        hasFDerivAt_const _ _
      simpa only [MvPolynomial.eval_C] using hc
    · intro a
      simp only [ContinuousLinearMap.zero_apply, pderiv_C, map_zero]
  next p q hp hq =>
    obtain ⟨Dp, hp, hpcoord⟩ := hp
    obtain ⟨Dq, hq, hqcoord⟩ := hq
    refine ⟨Dp + Dq, ?_, ?_⟩
    · have heval_add :
          (fun y : Vec 3 => MvPolynomial.eval (fun b => y b) (p + q)) =
            ((fun y : Vec 3 => MvPolynomial.eval (fun b => y b) p) +
              (fun y : Vec 3 => MvPolynomial.eval (fun b => y b) q)) := by
        funext y
        simp only [Pi.add_apply, map_add]
      rw [heval_add]
      exact hp.add hq
    · intro a
      simp only [ContinuousLinearMap.add_apply, hpcoord, hqcoord, map_add]
  next p i hp =>
    obtain ⟨Dp, hp, hpcoord⟩ := hp
    let coord : Vec 3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
    have hcoord : HasFDerivAt (fun y : Vec 3 => y i) coord x := by
      change HasFDerivAt (⇑coord) coord x
      exact coord.hasFDerivAt
    have hunit (a : Fin 3) :
        coord (EuclideanSpace.single a 1) = if a = i then 1 else 0 := by
      change (EuclideanSpace.single a (1 : ℝ) : Vec 3) i =
        (if a = i then 1 else 0)
      by_cases h : a = i
      · subst i
        simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, Pi.single_apply, h, Ne.symm h]
    have hvar (a : Fin 3) :
        pderiv a (X i : MvPolynomial (Fin 3) ℝ) = if a = i then 1 else 0 := by
      first
      | exact pderiv_X a i
      | by_cases h : a = i
        · subst i
          simp [pderiv_X]
        · simp [pderiv_X, h, Ne.symm h]
    have hprod (a : Fin 3) :
        pderiv a (p * X i) = pderiv a p * X i + p * pderiv a (X i) := by
      simpa only [smul_eq_mul, mul_comm, add_comm] using
        (pderiv a).leibniz p (X i : MvPolynomial (Fin 3) ℝ)
    refine ⟨MvPolynomial.eval (fun b => x b) p • coord + x i • Dp, ?_, ?_⟩
    · let f : Vec 3 → ℝ := fun y => MvPolynomial.eval (fun b => y b) p
      let g : Vec 3 → ℝ := fun y => y i
      have hmul : HasFDerivAt (f * g) _ x := hp.mul hcoord
      have hfun :
          f * g = (fun y : Vec 3 => MvPolynomial.eval (fun b => y b) (p * X i)) := by
        funext y
        change f y * g y = MvPolynomial.eval (fun b => y b) (p * X i)
        simp only [f, g, map_mul, MvPolynomial.eval_X]
      have hmap :
          f x • coord + g x • Dp =
            MvPolynomial.eval (fun b => x b) p • coord + x i • Dp := by
        ext v
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul]
        change f x * v.ofLp i + g x * Dp v =
          MvPolynomial.eval (fun b => x.ofLp b) p * v.ofLp i + x.ofLp i * Dp v
        rfl
      have hmul_eval := (congrArg (fun F : Vec 3 → ℝ =>
        HasFDerivAt F (f x • coord + g x • Dp) x) hfun).mp hmul
      rw [hmap] at hmul_eval
      exact hmul_eval
    · intro a
      have heval :
          MvPolynomial.eval (fun b => x b) (pderiv a (X i)) = coord (EuclideanSpace.single a 1) := by
        rw [hvar, hunit]
        split <;> simp only [map_one, map_zero]
      simp only [hprod, map_add, map_mul, MvPolynomial.eval_X, heval,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        hpcoord] <;> ring

/-- Polynomial angular momentum evaluates to differentiation in the ambient rotation direction. -/
theorem hm_polynomial_angularMomentum_eval
    (P : MvPolynomial (Fin 3) ℝ) (i j : Fin 3) (x : Vec 3) :
    MvPolynomial.eval (fun a => x a)
        (X i * pderiv j P - X j * pderiv i P) =
      fderiv ℝ (fun y : Vec 3 => MvPolynomial.eval (fun a => y a) P) x
        (x i • (EuclideanSpace.single j 1 : Vec 3) -
          x j • (EuclideanSpace.single i 1 : Vec 3)) := by
  obtain ⟨D, hD, hcoord⟩ := hm_polynomial_hasFDerivAt_coordinates P x
  rw [hD.fderiv]
  simp only [map_sub, map_mul, MvPolynomial.eval_X, map_smul, smul_eq_mul, hcoord]

end

end Schauder
