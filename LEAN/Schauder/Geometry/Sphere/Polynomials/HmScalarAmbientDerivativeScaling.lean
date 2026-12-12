import Schauder.Geometry.Sphere.Polynomials.HmScalarAmbientRadial

namespace Schauder

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem homogeneous_polynomial_ambient_fderiv_smul
    {d : ℕ} (P : MvPolynomial (Fin 3) ℝ) (hP : P.IsHomogeneous d)
    (r : ℝ) (x : Vec 3) :
    let F : Vec 3 → ℝ := fun z => MvPolynomial.eval (fun i => z i) P
    r • fderiv ℝ F (r • x) = r ^ d • fderiv ℝ F x := by
  intro F
  let dilation : Vec 3 →L[ℝ] Vec 3 :=
    r • ContinuousLinearMap.id ℝ (Vec 3)
  have hdilation : (fun z : Vec 3 => r • z) = dilation := by
    funext z
    simp [dilation]
  have hscale : (fun z : Vec 3 => F (r • z)) =
      fun z => r ^ d * F z := by
    funext z
    change MvPolynomial.eval (fun i => (r • z) i) P =
      r ^ d * MvPolynomial.eval (fun i => z i) P
    have hcoord : r • (fun i : Fin 3 => z i) =
        (fun i : Fin 3 => (r • z) i) := by
      funext i
      simp only [Pi.smul_apply, PiLp.smul_apply]
    rw [← hcoord]
    exact hP.eval_smul r (fun i => z i)
  have hF : ContDiff ℝ 2 F := by
    change ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        MvPolynomial.eval ((EuclideanSpace.equiv (Fin 3) ℝ) z) P)
    exact (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap P).contDiff
  have hF_at : HasFDerivAt F (fderiv ℝ F (r • x)) (r • x) :=
    (hF.differentiable (by norm_num) (r • x)).hasFDerivAt
  have hdilation_at : HasFDerivAt (fun z : Vec 3 => r • z) dilation x := by
    simpa only [hdilation] using
      (dilation.hasFDerivAt : HasFDerivAt (⇑dilation) dilation x)
  have hchain := hF_at.comp x hdilation_at
  have hchain' :
      fderiv ℝ (fun z : Vec 3 => F (r • z)) x =
        fderiv ℝ F (r • x) ∘L dilation := by
    simpa only [Function.comp_def] using hchain.fderiv
  have hF_at_x : HasFDerivAt F (fderiv ℝ F x) x :=
    (hF.differentiable (by norm_num) x).hasFDerivAt
  have hscale_at :
      HasFDerivAt (fun z : Vec 3 => r ^ d * F z)
        (r ^ d • fderiv ℝ F x) x := by
    change HasFDerivAt (r ^ d • F) (r ^ d • fderiv ℝ F x) x
    exact hF_at_x.const_smul (r ^ d)
  have hderiv_eq :
      fderiv ℝ (fun z : Vec 3 => F (r • z)) x =
        fderiv ℝ (fun z : Vec 3 => r ^ d * F z) x :=
    congrArg (fun g : Vec 3 → ℝ => fderiv ℝ g x) hscale
  have hmaps :
      fderiv ℝ F (r • x) ∘L dilation =
        r ^ d • fderiv ℝ F x :=
    hchain'.symm.trans (hderiv_eq.trans hscale_at.fderiv)
  ext v
  have hv := congrArg (fun T : Vec 3 →L[ℝ] ℝ => T v) hmaps
  simpa [dilation] using hv

end Schauder
