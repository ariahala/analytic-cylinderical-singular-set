import Schauder.Geometry.Sphere.Polynomials.HmScalarRadialDerivatives
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.SecondDerivative

namespace Schauder

/-- The ambient gradient and Hessian of a homogeneous polynomial evaluated in
the radial direction at the evaluation point. -/
theorem homogeneous_polynomial_ambient_radial {ι : Type*} [Fintype ι]
    {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d)
    (x : EuclideanSpace ℝ ι) :
    let f := fun z : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => z i) p
    fderiv ℝ f x x = (d : ℝ) * f x ∧
    fderiv ℝ (fderiv ℝ f) x x x = (d : ℝ) * ((d : ℝ) - 1) * f x := by
  let f : EuclideanSpace ℝ ι → ℝ := fun z =>
    MvPolynomial.eval (fun i => z i) p
  have hf : ContDiff ℝ 2 f := by
    change ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ ι => MvPolynomial.eval ((EuclideanSpace.equiv ι ℝ) z) p)
    exact (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap p).contDiff
  have hrad := homogeneous_polynomial_radial_derivatives hp (fun i => x i)
  let γ : ℝ → EuclideanSpace ℝ ι := fun t => t • x
  have hline : (fun t : ℝ => f (γ t)) =
      fun t => MvPolynomial.eval (t • (fun i => x i)) p := by
    funext t
    simp only [f, γ, PiLp.smul_apply]
    rfl
  have hγ_one : γ 1 = x := by
    simp only [γ, one_smul]
  have hγ' : HasDerivAt γ x 1 := by
    simpa only [γ, one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have hdf : HasFDerivAt f (fderiv ℝ f (γ 1)) (γ 1) :=
    (hf.differentiable (by norm_num) (γ 1)).hasFDerivAt
  have hfirst := hdf.comp_hasDerivAt (1 : ℝ) hγ'
  have hradial_first :
      deriv (fun t : ℝ => f (γ t)) 1 = (d : ℝ) * f x := by
    rw [hline]
    simpa [f] using hrad.1
  have hambient_first : fderiv ℝ f x x = (d : ℝ) * f x := by
    rw [← hradial_first]
    simpa only [hγ_one, Function.comp_def] using hfirst.deriv.symm
  have hγ_deriv : deriv γ = fun _ => x := by
    funext t
    simpa only [γ, one_smul] using ((hasDerivAt_id' t).smul_const x).deriv
  have hγ'' : iteratedDeriv 2 γ 1 = 0 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hγ_deriv, deriv_const]
  have hγ : ContDiffAt ℝ 2 γ 1 := by
    change ContDiffAt ℝ 2 (fun t : ℝ => t • x) 1
    exact (contDiff_id.smul_const x).contDiffAt
  have hf_at : ContDiffAt ℝ 2 f (γ 1) := hf.contDiffAt
  have hchain := TauCeti.iteratedDeriv_two_comp hf_at hγ
  have hchain_radial :
      deriv (deriv (fun t : ℝ => f (γ t))) 1 =
        fderiv ℝ (fderiv ℝ f) x x x := by
    have hvelocity : deriv γ 1 = x := hγ'.deriv
    simp only [hvelocity, hγ'', hγ_one, map_zero, zero_add, add_zero] at hchain
    simpa only [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_zero] using hchain
  have hradial_second :
      deriv (deriv (fun t : ℝ => f (γ t))) 1 =
        (d : ℝ) * ((d : ℝ) - 1) * f x := by
    rw [hline]
    simpa only [f] using hrad.2
  have hambient_second :
      fderiv ℝ (fderiv ℝ f) x x x =
        (d : ℝ) * ((d : ℝ) - 1) * f x :=
    hchain_radial.symm.trans hradial_second
  exact ⟨hambient_first, hambient_second⟩

end Schauder
