import Schauder.Geometry.Sphere.Spectral.HmProjectedCoordinateProductDecomposition
import Schauder.Geometry.Sphere.Polynomials.HmCoordinateHarmonicCorrection
import Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumEval
import Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumHomogeneous
import Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumLaplacian
import Schauder.Geometry.Sphere.LowModes.HmLinearAmbientModes

open private Schauder.hm_pderiv_product Schauder.hm_pderiv_coordinate
  Schauder.hm_pderiv_commute from Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumLaplacian
open private MvPolynomial.laplacian Schauder.hm_correction_pderiv_isHomogeneous
  from Schauder.Geometry.Sphere.Polynomials.HmCoordinateHarmonicCorrection
open private Schauder.hm_weight_eq_sum from Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumHomogeneous
open private Schauder.hm_polynomial_hasFDerivAt_coordinates
  from Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumEval

namespace Schauder

open MvPolynomial
open scoped BigOperators InnerProductSpace

noncomputable section

private abbrev HmModePoly := MvPolynomial (Fin 3) ℝ

private def hmModeEval (x : Vec 3) : HmModePoly →+* ℝ :=
  MvPolynomial.eval (fun i => x i)

private theorem hmMode_eval_X (x : Vec 3) (i : Fin 3) :
    hmModeEval x (X i) = x i :=
  MvPolynomial.eval_X i

private theorem hmMode_eval_C (x : Vec 3) (r : ℝ) :
    hmModeEval x (C r) = r :=
  MvPolynomial.eval_C _

private def hmModeGrad (p : HmModePoly) (x : Vec 3) : Vec 3 :=
  WithLp.toLp 2 (fun i : Fin 3 => hmModeEval x (pderiv i p))

private def hmModeBasis (i : Fin 3) : Vec 3 := EuclideanSpace.single i 1

private theorem hmMode_ext {u v : Vec 3} (h : ∀ i : Fin 3, u i = v i) : u = v :=
  congrArg (WithLp.toLp 2) (funext h : WithLp.ofLp u = WithLp.ofLp v)

private theorem hmMode_ext_three {u v : Vec 3}
    (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) (h₂ : u 2 = v 2) : u = v := by
  apply hmMode_ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private theorem hmMode_basis_apply (i j : Fin 3) :
    hmModeBasis j i = if i = j then 1 else 0 := by
  change (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i = _
  by_cases h : i = j
  · subst j
    simp only [Pi.single_apply, if_true]
  · simp only [Pi.single_apply, h, Ne.symm h, if_false]

private theorem hmMode_add_apply (u v : Vec 3) (i : Fin 3) :
    (u + v) i = u i + v i := rfl

private theorem hmMode_sub_apply (u v : Vec 3) (i : Fin 3) :
    (u - v) i = u i - v i := rfl

private theorem hmMode_smul_apply (r : ℝ) (u : Vec 3) (i : Fin 3) :
    (r • u) i = r * u i := rfl

private theorem hmMode_inner (u v : Vec 3) :
    ⟪u, v⟫_ℝ = ∑ i : Fin 3, u i * v i := by
  change (∑ i : Fin 3, ⟪u i, v i⟫_ℝ) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply, mul_comm]

private theorem hmMode_unit (θ : hmSphere) : ⟪θ.val, θ.val⟫_ℝ = 1 := by
  have hn : ‖θ.val‖ = 1 :=
    by simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property
  rw [real_inner_self_eq_norm_sq, hn, one_pow]

private def hmModeProj (θ : hmSphere) : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun := hmTangentProjection θ
  map_add' u v := by
    apply hmMode_ext
    intro i
    simp only [hmTangentProjection, inner_add_left, hmMode_add_apply,
      hmMode_sub_apply, hmMode_smul_apply]
    ring
  map_smul' r u := by
    change hmTangentProjection θ (r • u) = r • hmTangentProjection θ u
    apply hmMode_ext
    intro i
    simp only [hmTangentProjection, real_inner_smul_left, hmMode_sub_apply,
      hmMode_smul_apply]
    ring

private theorem hmMode_proj_radial (θ : hmSphere) : hmModeProj θ θ.val = 0 := by
  change θ.val - ⟪θ.val, θ.val⟫_ℝ • θ.val = 0
  rw [hmMode_unit, one_smul, sub_self]

private def hmModeHess (p : HmModePoly) (x : Vec 3) : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun v := ∑ j : Fin 3, v j • hmModeGrad (pderiv j p) x
  map_add' u v := by
    simp only [hmMode_add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    change (∑ j : Fin 3, (r * v j) • hmModeGrad (pderiv j p) x) =
      r • ∑ j : Fin 3, v j • hmModeGrad (pderiv j p) x
    simp only [mul_smul, Finset.smul_sum]

private theorem hmMode_hess_basis (p : HmModePoly) (x : Vec 3) (j : Fin 3) :
    hmModeHess p x (hmModeBasis j) = hmModeGrad (pderiv j p) x := by
  change (∑ k : Fin 3, hmModeBasis j k • hmModeGrad (pderiv k p) x) = _
  simp [hmMode_basis_apply, ite_smul]

private theorem hmMode_hess_apply (p : HmModePoly) (x v : Vec 3) (i : Fin 3) :
    hmModeHess p x v i = ∑ j : Fin 3, v j * hmModeEval x (pderiv i (pderiv j p)) := by
  let coord : Vec 3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
  change coord (∑ j : Fin 3, v j • hmModeGrad (pderiv j p) x) = _
  rw [map_sum]
  rfl

private theorem hmMode_hess_symm (p : HmModePoly) (x u v : Vec 3) :
    ⟪hmModeHess p x u, v⟫_ℝ = ⟪u, hmModeHess p x v⟫_ℝ := by
  simp only [hmMode_inner, hmMode_hess_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Schauder.hm_pderiv_commute j i p]
  ring

private theorem hmMode_hess_trace (p : HmModePoly) (x : Vec 3)
    (hp : MvPolynomial.laplacian p = 0) :
    (∑ i : Fin 3, hmModeHess p x (hmModeBasis i) i) = 0 := by
  change (∑ i : Fin 3, pderiv i (pderiv i p)) = 0 at hp
  calc
    (∑ i : Fin 3, hmModeHess p x (hmModeBasis i) i) =
        hmModeEval x (∑ i : Fin 3, pderiv i (pderiv i p)) := by
      simp only [hmMode_hess_basis, map_sum] <;> rfl
    _ = 0 := by rw [hp, map_zero]

private theorem hmMode_euler_monomial (e : Fin 3 →₀ ℕ) (r : ℝ) (i : Fin 3) :
    X i * pderiv i (monomial e r) = monomial e ((e i : ℝ) * r) := by
  rw [pderiv_monomial]
  by_cases hz : e i = 0
  · simp [hz]
  · have hle : Finsupp.single i 1 ≤ e := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [Finsupp.single_eq_same] using (show 1 ≤ e i by omega)
      · simp [Finsupp.single_apply, hj, Ne.symm hj]
    have he : Finsupp.single i 1 + (e - Finsupp.single i 1) = e :=
      (add_comm _ _).trans (tsub_add_cancel_of_le hle)
    change monomial (Finsupp.single i 1) (1 : ℝ) * _ = _
    simp [monomial_mul, he, nsmul_eq_mul, mul_comm]

private theorem hmMode_degree_sum {p : HmModePoly} {d : ℕ} (hp : p.IsHomogeneous d)
    {e : Fin 3 →₀ ℕ} (he : e ∈ p.support) : (∑ i : Fin 3, e i) = d := by
  have hw := hp (MvPolynomial.mem_support_iff.mp he)
  rw [Schauder.hm_weight_eq_sum] at hw
  change (∑ i ∈ e.support, e i) = d at hw
  rw [← hw]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
    not_ne_iff.mp (fun h => hi (Finsupp.mem_support_iff.mpr h)))

private theorem hmMode_euler {p : HmModePoly} {d : ℕ} (hp : p.IsHomogeneous d) :
    (∑ i : Fin 3, X i * pderiv i p) = C (d : ℝ) * p := by
  calc
    (∑ i : Fin 3, X i * pderiv i p) =
        ∑ e ∈ p.support, ∑ i : Fin 3, X i * pderiv i (monomial e (p.coeff e)) := by
      conv_lhs => rw [p.as_sum]
      simp only [map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ e ∈ p.support, C (d : ℝ) * monomial e (p.coeff e) := by
      apply Finset.sum_congr rfl
      intro e he
      have hd : (∑ i : Fin 3, (e i : ℝ)) = (d : ℝ) := by
        exact_mod_cast hmMode_degree_sum hp he
      simp only [hmMode_euler_monomial, ← map_sum, ← Finset.sum_mul, hd]
      change monomial e _ = monomial 0 (d : ℝ) * monomial e (p.coeff e)
      rw [monomial_mul, zero_add]
    _ = C (d : ℝ) * p := by rw [← Finset.mul_sum, ← p.as_sum]

private theorem hmMode_grad_radial {p : HmModePoly} {d : ℕ}
    (hp : p.IsHomogeneous d) (x : Vec 3) :
    ⟪hmModeGrad p x, x⟫_ℝ = (d : ℝ) * hmModeEval x p := by
  have h := congrArg (hmModeEval x) (hmMode_euler hp)
  change hmModeEval x _ = hmModeEval x _ at h
  simp only [map_sum, map_mul, hmModeEval, eval_X, eval_C] at h
  rw [hmMode_inner]
  change (∑ i : Fin 3, hmModeEval x (pderiv i p) * x i) = _
  simpa only [hmModeEval, mul_comm (MvPolynomial.eval (fun j => x j) (pderiv _ p))] using h

private theorem hmMode_hess_radial {p : HmModePoly} {d : ℕ}
    (hp : p.IsHomogeneous d) (x : Vec 3) :
    hmModeHess p x x = ((d : ℝ) - 1) • hmModeGrad p x := by
  apply hmMode_ext
  intro i
  have h := congrArg (fun q : HmModePoly => hmModeEval x (pderiv i q)) (hmMode_euler hp)
  change hmModeEval x (pderiv i _) = hmModeEval x (pderiv i _) at h
  simp only [map_sum, Schauder.hm_pderiv_product, map_add, map_mul, pderiv_C, zero_mul,
    zero_add, Schauder.hm_pderiv_coordinate, hmModeEval, eval_X, eval_C] at h
  have hδ : (∑ j : Fin 3, MvPolynomial.eval (fun k => x k)
      (if i = j then (1 : HmModePoly) else 0) *
        MvPolynomial.eval (fun k => x k) (pderiv j p)) =
      hmModeEval x (pderiv i p) := by
    simp [apply_ite, ite_mul, eq_comm, hmModeEval]
  rw [Finset.sum_add_distrib, hδ] at h
  rw [hmMode_hess_apply, hmMode_smul_apply]
  change (∑ j : Fin 3, x j * MvPolynomial.eval (fun k => x k) (pderiv i (pderiv j p))) =
    ((d : ℝ) - 1) * MvPolynomial.eval (fun k => x k) (pderiv i p)
  change MvPolynomial.eval (fun k => x k) (pderiv i p) +
      (∑ j : Fin 3, x j * MvPolynomial.eval (fun k => x k) (pderiv i (pderiv j p))) =
    (d : ℝ) * MvPolynomial.eval (fun k => x k) (pderiv i p) at h
  linarith only [h]

private theorem hmMode_partial_harmonic (p : HmModePoly) (a : Fin 3)
    (hp : MvPolynomial.laplacian p = 0) :
    MvPolynomial.laplacian (pderiv a p) = 0 := by
  change (∑ j : Fin 3, pderiv j (pderiv j (pderiv a p))) = 0
  change (∑ j : Fin 3, pderiv j (pderiv j p)) = 0 at hp
  calc
    (∑ j : Fin 3, pderiv j (pderiv j (pderiv a p))) =
        ∑ j : Fin 3, pderiv a (pderiv j (pderiv j p)) := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        pderiv j (pderiv j (pderiv a p)) = pderiv j (pderiv a (pderiv j p)) :=
          congrArg (fun q => pderiv j q) (Schauder.hm_pderiv_commute j a p)
        _ = _ := Schauder.hm_pderiv_commute j a (pderiv j p)
    _ = 0 := by rw [← map_sum, hp, map_zero]

private def hmModeCross (u v : Vec 3) : Vec 3 :=
  WithLp.toLp 2 (![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] : Fin 3 → ℝ)

private theorem hmMode_cross_zero (u v : Vec 3) :
    hmModeCross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

private theorem hmMode_cross_one (u v : Vec 3) :
    hmModeCross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

private theorem hmMode_cross_two (u v : Vec 3) :
    hmModeCross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

private theorem hmMode_cross_swap (u v : Vec 3) : hmModeCross u v = -hmModeCross v u := by
  have hneg (w : Vec 3) (i : Fin 3) : (-w) i = -(w i) := rfl
  apply hmMode_ext_three <;>
    simp only [hneg, hmMode_cross_zero, hmMode_cross_one, hmMode_cross_two] <;> ring

private theorem hmMode_eval_delta (x : Vec 3) (i j : Fin 3) :
    hmModeEval x (pderiv i (X j)) = if i = j then 1 else 0 := by
  rw [Schauder.hm_pderiv_coordinate]
  split <;> simp only [map_one, map_zero]

private theorem hmMode_grad_coord_mul (p : HmModePoly) (a : Fin 3) (x : Vec 3) :
    hmModeGrad (X a * p) x =
      hmModeEval x p • hmModeBasis a + x a • hmModeGrad p x := by
  apply hmMode_ext
  intro i
  change hmModeEval x (pderiv i (X a * p)) =
    hmModeEval x p * hmModeBasis a i + x a * hmModeEval x (pderiv i p)
  simp only [Schauder.hm_pderiv_product, map_add, map_mul, hmMode_eval_delta,
    hmMode_eval_X, hmMode_basis_apply]
  ring

private theorem hmMode_angular_grad (p : HmModePoly) (a : Fin 3) (x : Vec 3) :
    hmModeGrad (X (a + 1) * pderiv (a + 2) p - X (a + 2) * pderiv (a + 1) p) x =
      hmModeCross (hmModeGrad p x) (hmModeBasis a) +
        hmModeHess p x (hmModeCross (hmModeBasis a) x) := by
  let b : Fin 3 := a + 1
  let k : Fin 3 := a + 2
  have hframe (v : Vec 3) :
      hmModeCross v (hmModeBasis a) = v k • hmModeBasis b - v b • hmModeBasis k := by
    change hmModeCross v (hmModeBasis a) =
      v (a + 2) • hmModeBasis (a + 1) - v (a + 1) • hmModeBasis (a + 2)
    fin_cases a
    · change hmModeCross v (hmModeBasis 0) =
        v ((0 : Fin 3) + 2) • hmModeBasis (0 + 1) -
          v ((0 : Fin 3) + 1) • hmModeBasis (0 + 2)
      rw [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide]
      apply hmMode_ext_three <;>
        simp +decide only [hmMode_cross_zero, hmMode_cross_one, hmMode_cross_two,
          hmMode_sub_apply, hmMode_smul_apply, hmMode_basis_apply, if_true, if_false,
          mul_zero, mul_one] <;> ring
    · change hmModeCross v (hmModeBasis 1) =
        v ((1 : Fin 3) + 2) • hmModeBasis (1 + 1) -
          v ((1 : Fin 3) + 1) • hmModeBasis (1 + 2)
      rw [show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide]
      apply hmMode_ext_three <;>
        simp +decide only [hmMode_cross_zero, hmMode_cross_one, hmMode_cross_two,
          hmMode_sub_apply, hmMode_smul_apply, hmMode_basis_apply, if_true, if_false,
          mul_zero, mul_one] <;> ring
    · change hmModeCross v (hmModeBasis 2) =
        v ((2 : Fin 3) + 2) • hmModeBasis (2 + 1) -
          v ((2 : Fin 3) + 1) • hmModeBasis (2 + 2)
      rw [show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide]
      apply hmMode_ext_three <;>
        simp +decide only [hmMode_cross_zero, hmMode_cross_one, hmMode_cross_two,
          hmMode_sub_apply, hmMode_smul_apply, hmMode_basis_apply, if_true, if_false,
          mul_zero, mul_one] <;> ring
  have hdir : hmModeCross (hmModeBasis a) x = x b • hmModeBasis k - x k • hmModeBasis b := by
    rw [hmMode_cross_swap (hmModeBasis a) x, hframe, neg_sub]
  rw [hframe, hdir, map_sub, map_smul, map_smul, hmMode_hess_basis, hmMode_hess_basis]
  apply hmMode_ext
  intro i
  change hmModeEval x (pderiv i (X b * pderiv k p - X k * pderiv b p)) =
    (hmModeEval x (pderiv k p) * hmModeBasis b i -
      hmModeEval x (pderiv b p) * hmModeBasis k i) +
      (x b * hmModeEval x (pderiv i (pderiv k p)) -
        x k * hmModeEval x (pderiv i (pderiv b p)))
  have hang :
      hmModeEval x (X b * pderiv k (pderiv i p) - X k * pderiv b (pderiv i p)) =
        x b * hmModeEval x (pderiv i (pderiv k p)) -
          x k * hmModeEval x (pderiv i (pderiv b p)) := by
    obtain ⟨L, hL, hcoord⟩ :=
      Schauder.hm_polynomial_hasFDerivAt_coordinates (pderiv i p) x
    change MvPolynomial.eval (fun j => x j)
      (X b * pderiv k (pderiv i p) - X k * pderiv b (pderiv i p)) = _
    rw [hm_polynomial_angularMomentum_eval, hL.fderiv]
    simp only [map_sub, map_smul, smul_eq_mul, hcoord,
      Schauder.hm_pderiv_commute k i p, Schauder.hm_pderiv_commute b i p, hmModeEval]
  rw [← hang]
  simp only [map_sub, Schauder.hm_pderiv_product, map_add, map_mul,
    hmMode_eval_delta, hmMode_eval_X, hmMode_basis_apply,
    Schauder.hm_pderiv_commute i k p, Schauder.hm_pderiv_commute i b p]
  ring

private theorem hmMode_rotation_sign (g : Vec 3) (θ : hmSphere) :
    -hmModeCross θ.val g = hmRotationMode g θ := by
  change -hmModeCross θ.val g = hmModeCross g θ.val
  rw [hmMode_cross_swap θ.val g, neg_neg]

private theorem hmMode_degree_zero {p : HmModePoly} (hp : p.IsHomogeneous 0) :
    p = C (p.coeff 0) := by
  classical
  have hz (e : Fin 3 →₀ ℕ) (he : e ∈ p.support) : e = 0 := by
    have hs := hmMode_degree_sum hp he
    ext i
    have hi : e i ≤ ∑ j : Fin 3, e j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    change e i = 0
    omega
  by_cases h : (0 : Fin 3 →₀ ℕ) ∈ p.support
  · have hs : p.support = {0} := by
      ext e
      simp only [Finset.mem_singleton]
      exact ⟨hz e, fun he => he.symm ▸ h⟩
    conv_lhs => rw [p.as_sum, hs, Finset.sum_singleton]
    rfl
  · have hs : p.support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun e he => h (hz e he ▸ he))
    conv_lhs => rw [p.as_sum, hs, Finset.sum_empty]
    rw [show p.coeff 0 = 0 from not_ne_iff.mp (fun hn => h (MvPolynomial.mem_support_iff.mpr hn)),
      map_zero]

theorem hm_harmonic_coordinate_product_mem_mode_span
    (d : ℕ) (H : MvPolynomial (Fin 3) ℝ) (hH : H.IsHomogeneous d)
    (hLap : MvPolynomial.laplacian H = 0) (a : Fin 3) :
    (fun θ : hmSphere =>
      MvPolynomial.eval (fun i : Fin 3 => θ.val i) H •
        hmTangentProjection θ (EuclideanSpace.single a 1)) ∈
      Submodule.span ℝ {u : hmSphere → Vec 3 | ∃ (e : ℕ)
        (K : MvPolynomial (Fin 3) ℝ),
        K.IsHomogeneous e ∧ MvPolynomial.laplacian K = 0 ∧
          let g : hmSphere → Vec 3 := fun θ =>
            WithLp.toLp 2 (fun i : Fin 3 =>
              MvPolynomial.eval (fun j : Fin 3 => θ.val j) (K.pderiv i))
          (u = (fun θ => hmTangentProjection θ (g θ)) ∨
            u = (fun θ => hmRotationMode (g θ) θ))} := by
  let modes : Set (hmSphere → Vec 3) := {u | ∃ (e : ℕ) (K : HmModePoly),
    K.IsHomogeneous e ∧ MvPolynomial.laplacian K = 0 ∧
      (u = (fun θ => hmModeProj θ (hmModeGrad K θ.val)) ∨
       u = (fun θ => hmRotationMode (hmModeGrad K θ.val) θ))}
  let S := Submodule.span ℝ modes
  let U : hmSphere → Vec 3 := fun θ => hmModeEval θ.val H • hmModeProj θ (hmModeBasis a)
  change U ∈ S
  have hgrad (n : ℕ) (P : HmModePoly) (hP : P.IsHomogeneous n)
      (hΔ : MvPolynomial.laplacian P = 0) :
      (fun θ => hmModeProj θ (hmModeGrad P θ.val)) ∈ S :=
    Submodule.subset_span ⟨n, P, hP, hΔ, Or.inl rfl⟩
  have hrot (n : ℕ) (P : HmModePoly) (hP : P.IsHomogeneous n)
      (hΔ : MvPolynomial.laplacian P = 0) :
      (fun θ => hmRotationMode (hmModeGrad P θ.val) θ) ∈ S :=
    Submodule.subset_span ⟨n, P, hP, hΔ, Or.inr rfl⟩
  have hX (i : Fin 3) : (X i : HmModePoly).IsHomogeneous 1 := by
    first
    | exact isHomogeneous_X ℝ i
    | exact isHomogeneous_X i
  by_cases hd : d = 0
  · subst d
    have hlinear : MvPolynomial.laplacian (X a : HmModePoly) = 0 := by
      change (∑ i : Fin 3, pderiv i (pderiv i (X a : HmModePoly))) = 0
      have hi (i : Fin 3) : pderiv i (pderiv i (X a : HmModePoly)) = 0 := by
        rw [Schauder.hm_pderiv_coordinate]
        split <;> simp
      simp only [hi, Finset.sum_const_zero]
    have hg (x : Vec 3) : hmModeGrad (X a) x = hmModeBasis a := by
      apply hmMode_ext
      intro i
      change hmModeEval x (pderiv i (X a)) = hmModeBasis a i
      rw [hmMode_eval_delta, hmMode_basis_apply]
    have hU : U = H.coeff 0 • (fun θ => hmModeProj θ (hmModeGrad (X a) θ.val)) := by
      funext θ
      change hmModeEval θ.val H • hmModeProj θ (hmModeBasis a) =
        H.coeff 0 • hmModeProj θ (hmModeGrad (X a) θ.val)
      have he : hmModeEval θ.val H = H.coeff 0 := by
        calc
          hmModeEval θ.val H = hmModeEval θ.val (C (H.coeff 0)) :=
            congrArg (hmModeEval θ.val) (hmMode_degree_zero hH)
          _ = _ := hmMode_eval_C θ.val (H.coeff 0)
      rw [he, hg]
    rw [hU]
    exact S.smul_mem _ (hgrad 1 (X a) (hX a) hlinear)
  · have hd' : 1 ≤ d := by omega
    let m : ℝ := d
    let t : ℝ := (2 * m + 1)⁻¹
    let Q : HmModePoly := ∑ i : Fin 3, X i ^ 2
    let D : HmModePoly := pderiv a H
    let J : HmModePoly := X a * H - C t * (Q * D)
    let A : HmModePoly := X (a + 1) * pderiv (a + 2) H - X (a + 2) * pderiv (a + 1) H
    have hJ : J.IsHomogeneous (d + 1) ∧ MvPolynomial.laplacian J = 0 :=
      hm_coordinate_harmonic_correction hd' a H hH hLap
    -- The correction theorem uses this same partial derivative. Its harmonicity
    -- follows by commuting the partial derivative with the polynomial Laplacian.
    have hD : D.IsHomogeneous (d - 1) :=
      Schauder.hm_correction_pderiv_isHomogeneous hd' a H hH
    have hDL : MvPolynomial.laplacian D = 0 := hmMode_partial_harmonic H a hLap
    have hA : A.IsHomogeneous d := hm_polynomial_angularMomentum_isHomogeneous hH _ _
    have hAL : MvPolynomial.laplacian A = 0 := by
      change (∑ i : Fin 3, pderiv i (pderiv i A)) = 0
      change (∑ i : Fin 3, pderiv i (pderiv i H)) = 0 at hLap
      rw [show A = X (a + 1) * pderiv (a + 2) H - X (a + 2) * pderiv (a + 1) H
        from rfl, hm_polynomial_angularMomentum_commutes_laplacian, hLap]
      simp only [map_zero, mul_zero, sub_self]
    let V : hmSphere → Vec 3 := fun θ => hmModeProj θ (hmModeGrad J θ.val)
    let W : hmSphere → Vec 3 := fun θ => hmModeProj θ (hmModeGrad D θ.val)
    let R : hmSphere → Vec 3 := fun θ => hmRotationMode (hmModeGrad A θ.val) θ
    have hV : V ∈ S := hgrad (d + 1) J hJ.1 hJ.2
    have hW : W ∈ S := hgrad (d - 1) D hD hDL
    have hR : R ∈ S := hrot d A hA hAL
    have hQeval (θ : hmSphere) : hmModeEval θ.val Q = 1 := by
      have hu := hmMode_unit θ
      rw [hmMode_inner] at hu
      change hmModeEval θ.val (∑ i : Fin 3, (X i : HmModePoly) ^ 2) = 1
      rw [map_sum]
      simp_rw [pow_two, map_mul, hmMode_eval_X]
      exact hu
    have hQder (x : Vec 3) (i : Fin 3) :
        hmModeEval x (pderiv i Q) = 2 * x i := by
      have hterm (j : Fin 3) :
          pderiv i ((X j : HmModePoly) ^ 2) =
            (2 : HmModePoly) * (X j * (Pi.single i 1 : Fin 3 → HmModePoly) j) := by
        rw [pow_two, Schauder.hm_pderiv_product, Schauder.hm_pderiv_coordinate]
        by_cases h : i = j
        · subst j
          simp only [Pi.single_apply, eq_self, if_true, one_mul, mul_one]
          ring
        · simp only [Pi.single_apply, if_neg h, if_neg (Ne.symm h),
            zero_mul, mul_zero, add_zero]
      have hsum :
          pderiv i Q = ∑ j : Fin 3, pderiv i ((X j : HmModePoly) ^ 2) :=
        map_sum (pderiv i).toLinearMap (fun j : Fin 3 => (X j : HmModePoly) ^ 2)
          Finset.univ
      rw [hsum, map_sum]
      simp_rw [hterm]
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_apply, eq_self, if_true, mul_one, map_mul,
          map_ofNat, hmMode_eval_X] <;> ring
      · intro j _ hji
        simp only [Pi.single_apply, if_neg hji, if_neg (Ne.symm hji), mul_zero, map_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hJgrad (θ : hmSphere) :
        hmModeGrad J θ.val = hmModeGrad (X a * H) θ.val -
          t • ((2 * hmModeEval θ.val D) • θ.val + hmModeGrad D θ.val) := by
      apply hmMode_ext
      intro i
      change hmModeEval θ.val (pderiv i (X a * H - C t * (Q * D))) =
        hmModeEval θ.val (pderiv i (X a * H)) -
          t * ((2 * hmModeEval θ.val D) * θ.val i + hmModeEval θ.val (pderiv i D))
      simp only [map_sub, Schauder.hm_pderiv_product, pderiv_C, zero_mul, zero_add,
        map_mul, map_add, hmMode_eval_C, hmMode_eval_X, hQeval, hQder, one_mul]
      ring
    have hproject (θ : hmSphere) :
        hmModeProj θ (hmModeGrad (X a * H) θ.val) = V θ + t • W θ := by
      have hv : V θ = hmModeProj θ (hmModeGrad (X a * H) θ.val) - t • W θ := by
        change hmModeProj θ (hmModeGrad J θ.val) = _
        rw [hJgrad, map_sub, map_smul, map_add, map_smul, hmMode_proj_radial,
          smul_zero, zero_add] <;> rfl
      rw [hv, sub_add_cancel]
    have hspan : (m * (m + 1)) • U ∈ S := by
      have heq : (m * (m + 1)) • U = m • V + (m * t - 1) • W + R := by
        funext θ
        let x := θ.val
        let c := hmModeBasis a
        let g := hmModeGrad H x
        let B := hmModeHess H x
        have hcx : ⟪c, x⟫_ℝ = x a := by
          rw [hmMode_inner]
          change (∑ i : Fin 3, hmModeBasis a i * x i) = x a
          simp [hmMode_basis_apply, ite_mul]
        have hdec := hm_projected_coordinate_product_decomposition θ c g B m
          (hmModeEval x H) (hmMode_hess_symm H x) (hmMode_hess_trace H x hLap)
          (hmMode_grad_radial hH x) (hmMode_hess_radial hH x)
        change (m * (m + 1)) • hmModeProj θ (hmModeEval x H • c) =
          m • hmModeProj θ (hmModeEval x H • c + ⟪c, x⟫_ℝ • g) -
            hmModeCross x (hmModeCross g c + B (hmModeCross c x)) -
            hmModeProj θ (B c) at hdec
        have hang : hmModeCross g c + B (hmModeCross c x) = hmModeGrad A x :=
          (hmMode_angular_grad H a x).symm
        have hprod : hmModeEval x H • c + x a • g = hmModeGrad (X a * H) x :=
          (hmMode_grad_coord_mul H a x).symm
        have hpartial : hmModeProj θ (B c) = W θ :=
          congrArg (hmModeProj θ) (hmMode_hess_basis H x a)
        have hleft : hmModeProj θ (hmModeEval x H • c) = U θ :=
          (hmModeProj θ).map_smul (hmModeEval x H) c
        have hsign (v : Vec 3) : v - hmModeCross x (hmModeGrad A x) = v + R θ := by
          change v - hmModeCross θ.val (hmModeGrad A θ.val) =
            v + hmRotationMode (hmModeGrad A θ.val) θ
          rw [sub_eq_add_neg, hmMode_rotation_sign]
        rw [hleft, hcx, hprod, hang, hpartial, hproject θ, hsign] at hdec
        change (m * (m + 1)) • U θ = m • V θ + (m * t - 1) • W θ + R θ
        rw [hdec]
        apply hmMode_ext
        intro i
        simp only [hmMode_add_apply, hmMode_sub_apply, hmMode_smul_apply]
        ring
      rw [heq]
      exact S.add_mem (S.add_mem (S.smul_mem _ hV) (S.smul_mem _ hW)) hR
    have hm : 0 < m := by
      dsimp [m]
      exact_mod_cast Nat.pos_of_ne_zero hd
    have hs : m * (m + 1) ≠ 0 := ne_of_gt (mul_pos hm (by positivity))
    have h := S.smul_mem (m * (m + 1))⁻¹ hspan
    rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at h

end

end Schauder
