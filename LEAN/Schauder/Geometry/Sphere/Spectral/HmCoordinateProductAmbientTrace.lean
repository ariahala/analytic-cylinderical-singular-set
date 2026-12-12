import Schauder.Geometry.Sphere.Polynomials.HmScalarMixedRadialHessian

namespace Schauder

open scoped BigOperators

local notation "Vec" => (fun n : ℕ => EuclideanSpace ℝ (Fin n))

theorem hm_ambient_trace_coordinate_mul (F : Vec 3 → ℝ)
    (hF : ContDiff ℝ 2 F) (i : Fin 3) (x : Vec 3) :
    (∑ a : Fin 3,
      fderiv ℝ (fun y : Vec 3 =>
        fderiv ℝ (fun z : Vec 3 => z i * F z) y
          (EuclideanSpace.single a 1 : Vec 3)) x
        (EuclideanSpace.single a 1 : Vec 3)) =
      x i * (∑ a : Fin 3,
        fderiv ℝ (fun y : Vec 3 =>
          fderiv ℝ F y (EuclideanSpace.single a 1 : Vec 3)) x
          (EuclideanSpace.single a 1 : Vec 3)) +
      2 * fderiv ℝ F x (EuclideanSpace.single i 1 : Vec 3) := by
  let L₀ : Vec 3 →ₗ[ℝ] ℝ :=
    { toFun := fun y => y i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L : Vec 3 →L[ℝ] ℝ := L₀.toContinuousLinearMap
  have hL (y : Vec 3) : HasFDerivAt (fun z : Vec 3 => L z) L y :=
    L.hasFDerivAt
  have hdiff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hgradient (G : Vec 3 → ℝ) (hG : ContDiff ℝ 2 G) :
      HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) x := by
    have hgrad : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
    exact (hgrad.differentiable (by norm_num) x).hasFDerivAt
  have hdirectional (G : Vec 3 → ℝ) (hG : ContDiff ℝ 2 G) (v : Vec 3) :
      fderiv ℝ (fun y : Vec 3 => fderiv ℝ G y v) x v =
        fderiv ℝ (fderiv ℝ G) x v v := by
    have hv : HasFDerivAt (fun _ : Vec 3 => v) 0 x :=
      hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := v)
    have heval := (hgradient G hG).clm_apply hv
    change HasFDerivAt (fun y : Vec 3 => fderiv ℝ G y v) _ x at heval
    rw [heval.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,
      add_zero, zero_add]
  have hLF : ContDiff ℝ 2 (fun z : Vec 3 => L z * F z) :=
    L.contDiff.mul hF
  have hfirst (v : Vec 3) :
      (fun y : Vec 3 => fderiv ℝ (fun z : Vec 3 => L z * F z) y v) =
        (fun y : Vec 3 => L y * fderiv ℝ F y v + F y * L v) := by
    funext y
    have hprod := (hL y).mul (hdiff y).hasFDerivAt
    change HasFDerivAt (fun z : Vec 3 => L z * F z) _ y at hprod
    have heval := congrArg (fun D : Vec 3 →L[ℝ] ℝ => D v) hprod.fderiv
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, add_comm] using heval
  have hdiag (v : Vec 3) :
      fderiv ℝ (fderiv ℝ (fun z : Vec 3 => L z * F z)) x v v =
        L x * fderiv ℝ (fderiv ℝ F) x v v +
          2 * L v * fderiv ℝ F x v := by
    have hv : HasFDerivAt (fun _ : Vec 3 => v) 0 x :=
      hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := v)
    have hLv : HasFDerivAt (fun _ : Vec 3 => L v) 0 x :=
      hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := L v)
    have hdir := (hgradient F hF).clm_apply hv
    change HasFDerivAt (fun y : Vec 3 => fderiv ℝ F y v) _ x at hdir
    have hprod := ((hL x).mul hdir).add ((hdiff x).hasFDerivAt.mul hLv)
    change HasFDerivAt
      (fun y : Vec 3 => L y * fderiv ℝ F y v + F y * L v) _ x at hprod
    rw [← hfirst v] at hprod
    rw [← hdirectional (fun z : Vec 3 => L z * F z) hLF v, hprod.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply, map_zero, smul_eq_mul, mul_zero, add_zero,
      zero_add] <;> ring
  let e (a : Fin 3) : Vec 3 := EuclideanSpace.single a 1
  have hcoord (a : Fin 3) : L (e a) = if a = i then 1 else 0 := by
    change (Pi.single a (1 : ℝ) : Fin 3 → ℝ) i = _
    by_cases h : a = i
    · subst a
      simp only [Pi.single_apply, if_true]
    · simp only [Pi.single_apply, h, Ne.symm h, if_false]
  have hcorrection :
      (∑ a : Fin 3, 2 * L (e a) * fderiv ℝ F x (e a)) =
        2 * fderiv ℝ F x (e i) := by
    calc
      _ = ∑ a : Fin 3, if a = i then 2 * fderiv ℝ F x (e i) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : a = i
        · subst a
          simp only [hcoord, if_true, mul_one]
        · simp only [hcoord, h, if_false, mul_zero, zero_mul]
      _ = _ := by simp
  change
    (∑ a : Fin 3,
      fderiv ℝ (fun y : Vec 3 => fderiv ℝ (fun z : Vec 3 => L z * F z) y (e a))
        x (e a)) =
      L x * (∑ a : Fin 3, fderiv ℝ (fun y : Vec 3 => fderiv ℝ F y (e a)) x (e a)) +
        2 * fderiv ℝ F x (e i)
  simp_rw [hdirectional (fun z : Vec 3 => L z * F z) hLF, hdirectional F hF, hdiag]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcorrection]

end Schauder
