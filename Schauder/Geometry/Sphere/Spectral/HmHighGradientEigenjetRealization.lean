import Schauder.Geometry.Sphere.Spectral.HmHighGradientWeightedTrace
import Schauder.Geometry.Sphere.Sobolev.HmSmoothAmbientTangentSecondOrderRealization
import Schauder.Geometry.Sphere.Spectral.HmNonzeroEigenjetHigh
import Schauder.Geometry.Sphere.Spectral.HmAmbientGradientModeSmoothCore
import Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumEval
import Schauder.Geometry.Sphere.Spectral.HmHighDegreeDiagonalBound

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace

open private hm_polynomial_hasFDerivAt_coordinates from Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumEval

noncomputable section

-- The formal Laplacian in the ambient coordinate basis.
local notation "MvPolynomial.laplacian" =>
  (fun q : MvPolynomial (Fin 3) ℝ =>
    ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i q))

private theorem hm_highGradient_polynomial_contDiff
    (p : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ ⊤ (fun x : Vec 3 => MvPolynomial.eval (fun i => x i) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : Vec 3 => r))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
      let coord : Vec 3 →L[ℝ] ℝ := EuclideanSpace.proj i
      have hi : ContDiff ℝ ⊤ (fun x : Vec 3 => x i) := coord.contDiff
      simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hi

set_option maxHeartbeats 1000000 in

/-- A homogeneous harmonic polynomial of degree at least two supplies a
represented gradient eigenjet for the shifted harmonic angular graph. -/
theorem LinkAtlas.exists_hmHighGradientEigenjet
    (P : LinkAtlas 2 hmSphere) (d : ℕ) (hd : 2 ≤ d)
    (p : MvPolynomial (Fin 3) ℝ) (hp : p.IsHomogeneous d)
    (hh : MvPolynomial.laplacian p = 0) :
    let F : Vec 3 → ℝ := fun x => MvPolynomial.eval (fun i => x i) p
    let w : hmSphere → Vec 3 := fun θ => hmTangentProjection θ
      (WithLp.toLp 2 (fun i : Fin 3 =>
        fderiv ℝ F θ.val (EuclideanSpace.single i 1)))
    let eigenvalue : ℝ := (d : ℝ) * ((d : ℝ) + 1) - 2
    ∃ (u : HmSobolev P 2) (v : HmSobolev P 0),
      (∀ t : LinkJetIndex P 2, ∀ᵐ x ∂(volume : Measure (Vec 2)),
        (u.val t) x = hmWeightedJet P w t x) ∧
      hmLowerJet P (by decide : 0 ≤ 2) u.val = v.val ∧
      has_hm_angular_image P (s := 0) u (eigenvalue • v) := by
  intro F w eigenvalue
  let e (i : Fin 3) : Vec 3 := EuclideanSpace.single i 1
  have hcoord (q : MvPolynomial (Fin 3) ℝ) (x : Vec 3) (i : Fin 3) :
      fderiv ℝ (fun y : Vec 3 => MvPolynomial.eval (fun j => y j) q) x (e i) =
        MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i q) := by
    obtain ⟨D, hD, hDcoord⟩ := hm_polynomial_hasFDerivAt_coordinates q x
    rw [hD.fderiv]
    exact hDcoord i
  have htraceF (x : Vec 3) :
      (∑ i : Fin 3, fderiv ℝ (fun y : Vec 3 => fderiv ℝ F y (e i)) x (e i)) = 0 := by
    calc
      _ = ∑ i : Fin 3, MvPolynomial.eval (fun j => x j)
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfun : (fun y : Vec 3 => fderiv ℝ F y (e i)) =
            (fun y : Vec 3 => MvPolynomial.eval (fun j => y j) (MvPolynomial.pderiv i p)) :=
          funext fun y => hcoord p y i
        rw [hfun, hcoord]
      _ = 0 := by
        have hformal : (∑ i : Fin 3,
            MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) = 0 := hh
        simpa only [map_sum, map_zero] using
          congrArg (MvPolynomial.eval (fun j => x j)) hformal

  let g (x : Vec 3) : Vec 3 :=
    WithLp.toLp 2 (fun i : Fin 3 =>
      MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i p))
  let assemble : (Fin 3 → ℝ) →ₗ[ℝ] Vec 3 :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : ContDiff ℝ ⊤ g := by
    apply assemble.toContinuousLinearMap.contDiff.comp
    exact contDiff_pi.mpr fun i => hm_highGradient_polynomial_contDiff (MvPolynomial.pderiv i p)
  let U (x : Vec 3) : Vec 3 := g x - ⟪g x, x⟫_ℝ • x
  have hU : ContDiff ℝ ⊤ U := by
    change ContDiff ℝ ⊤ (fun x : Vec 3 => g x - ⟪g x, x⟫_ℝ • x)
    first
    | exact hg.sub ((hg.inner ℝ contDiff_id).smul contDiff_id)
    | exact hg.sub ((hg.inner contDiff_id).smul contDiff_id)
  have hw : (fun θ : hmSphere => U θ.val) = w := by
    funext θ
    have hgθ : g θ.val =
        WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ F θ.val (e i)) := by
      ext i
      exact (hcoord p θ.val i).symm
    change hmTangentProjection θ (g θ.val) =
      hmTangentProjection θ (WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ F θ.val (e i)))
    rw [hgθ]
  have htan (θ : hmSphere) : ⟪U θ.val, θ.val⟫_ℝ = 0 := by
    have hn : ‖θ.val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property
    have hself : ⟪θ.val, θ.val⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hn, one_pow]
    simp only [U, inner_sub_left, real_inner_smul_left, hself, mul_one, sub_self]
  obtain ⟨z, hz, hrep⟩ := P.exists_hmTangentSobolev_two_of_smooth_ambient U hU htan
  rw [hw] at hrep

  let value (i : Fin P.count) := hmJetComponent P z 0 (Nat.zero_le 2) i Fin.elim0
  let diag (i : Fin P.count) (a : Fin 3) :=
    hmJetComponent P z 2 (Nat.le_refl 2) i (fun _ => a)
  have htrace (i : Fin P.count) : ∀ᵐ x ∂(volume : Measure (Vec 2)),
      x ∈ P.integrationCell i →
        -(∑ a : Fin 3, (diag i a) x) - (value i) x = eigenvalue • (value i) x := by
    have hdiag : ∀ᵐ x ∂(volume : Measure (Vec 2)), ∀ a : Fin 3,
        (diag i a) x = hmWeightedJet P (s := 2) w ⟨⟨2, by decide⟩, i, fun _ => a⟩ x :=
      ae_all_iff.mpr fun a => hrep ⟨⟨2, by decide⟩, i, fun _ => a⟩
    have hvalue : ∀ᵐ x ∂(volume : Measure (Vec 2)),
        (value i) x = hmWeightedJet P (s := 2) w ⟨⟨0, by decide⟩, i, Fin.elim0⟩ x :=
      hrep ⟨⟨0, by decide⟩, i, Fin.elim0⟩
    filter_upwards [hvalue, hdiag] with x hx₀ hx₂
    intro hx
    simpa only [hx₀, hx₂] using
      (P.hm_high_gradient_weighted_trace_eigenvalue d hd p hp htraceF i x hx)
  have hgap : 4 ≤ eigenvalue := by
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hprod := mul_nonneg (sub_nonneg.mpr hdR)
      (show 0 ≤ (d : ℝ) + 3 by linarith only [hdR])
    change 4 ≤ (d : ℝ) * ((d : ℝ) + 1) - 2
    nlinarith only [hprod]
  have hne : eigenvalue ≠ 0 := by linarith only [hgap]
  have hzHigh : z ∈ hmHighSobolevSubspace P 2 :=
    hm_mem_highSobolevSubspace_of_nonzero_eigenjet P ⟨z, hz⟩ hne htrace

  let lower := hmLowerJet P (Nat.zero_le 2) z
  let idx (i : Fin P.count) : LinkJetIndex P 0 := ⟨0, i, Fin.elim0⟩
  have hlower (i : Fin P.count) : lower (idx i) = value i :=
    (congrArg (fun y : LinkJetL2 P 0 => y (idx i))
      (restrictLinkJetCLM_eq_hmLowerJet P (Nat.zero_le 2) z)).symm
  have horderZero (j : Fin (0 + 1)) : j = 0 := by
    apply Fin.ext
    have hj := j.isLt
    change j.val = 0
    omega
  have hlowerRep (t : LinkJetIndex P 0) : ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (lower t) x = hmWeightedJet P w t x := by
    obtain ⟨j, i, a⟩ := t
    have hj := horderZero j
    subst j
    have ha : a = (Fin.elim0 : Fin 0 → Fin 3) := funext fun k => Fin.elim0 k
    subst a
    change ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (lower (idx i)) x = hmWeightedJet P w (idx i) x
    rw [hlower]
    exact hrep ⟨⟨0, by decide⟩, i, Fin.elim0⟩
  have hlowerTan : lower ∈ hmTangentSobolevSubspace P 0 := by
    have hF : ∀ n : ℕ, ContDiff ℝ n F :=
      fun _ => (hm_highGradient_polynomial_contDiff p).of_le le_top
    obtain ⟨ht, hs⟩ := hm_ambient_gradient_modes_tangent_and_chart_smooth P F hF
    unfold hmTangentSobolevSubspace
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨w, fun θ => (ht θ).1, fun i n => (hs i n).1, hlowerRep⟩
  have hlowerId (y : LinkJetL2 P 0) : hmLowerJet P (Nat.zero_le 0) y = y := by
    have hcomp (t : LinkJetIndex P 0) : hmLowerJet P (Nat.zero_le 0) y t = y t := by
      obtain ⟨j, i, a⟩ := t
      have hj := horderZero j
      subst j
      rfl
    exact congrArg (WithLp.toLp 2) (funext hcomp)
  have hlowerHigh : lower ∈ hmHighSobolevSubspace P 0 := by
    refine ⟨hlowerTan, ?_⟩
    change hmLowerJet P (Nat.zero_le 0) lower ∈ (Submodule.span ℝ (hmLowJets P))ᗮ
    rw [hlowerId]
    exact hzHigh.2

  have hgraph (i : Fin P.count) : ∀ᵐ x ∂(volume : Measure (Vec 2)),
      -(∑ a : Fin 3, (diag i a) x) - (value i) x =
        ((eigenvalue • lower) (idx i)) x := by
    have hscale : ∀ᵐ x ∂(volume : Measure (Vec 2)),
        ((eigenvalue • lower) (idx i)) x = eigenvalue • (value i) x := by
      change ∀ᵐ x ∂(volume : Measure (Vec 2)),
        (eigenvalue • lower (idx i)) x = eigenvalue • (value i) x
      rw [hlower]
      exact Lp.coeFn_smul eigenvalue (value i)
    have hoff₀ : ∀ᵐ x ∂(volume : Measure (Vec 2)),
        x ∉ P.integrationCell i → (value i) x = 0 :=
      ae_eq_zero_off_integrationCell_hmTangentSobolev P hz ⟨⟨0, by decide⟩, i, Fin.elim0⟩
    have hoff₂ : ∀ᵐ x ∂(volume : Measure (Vec 2)), ∀ a : Fin 3,
        x ∉ P.integrationCell i → (diag i a) x = 0 :=
      ae_all_iff.mpr fun a =>
        ae_eq_zero_off_integrationCell_hmTangentSobolev P hz ⟨⟨2, by decide⟩, i, fun _ => a⟩
    filter_upwards [htrace i, hscale, hoff₀, hoff₂] with x hx hs h₀ h₂
    rw [hs]
    by_cases hc : x ∈ P.integrationCell i
    · exact hx hc
    · simp only [h₀ hc, fun a => h₂ a hc, Finset.sum_const_zero, neg_zero, sub_zero, smul_zero]

  let u : HmSobolev P 2 := ⟨z, hzHigh⟩
  let v : HmSobolev P 0 := ⟨lower, hlowerHigh⟩
  have hscaledValue (i : Fin P.count) :
      hmJetComponent P (eigenvalue • v).val 0 (Nat.zero_le 0) i Fin.elim0 =
        (eigenvalue • lower) (idx i) := by
    change hmJetComponent P (eigenvalue • lower) 0 (Nat.zero_le 0) i Fin.elim0 =
      (eigenvalue • lower) (idx i)
    calc
      _ = hmLowerJet P (Nat.zero_le 0) (eigenvalue • lower) (idx i) :=
        congrArg (fun y : LinkJetL2 P 0 => y (idx i))
          (restrictLinkJetCLM_eq_hmLowerJet P (Nat.zero_le 0) (eigenvalue • lower))
      _ = _ := congrArg (fun y : LinkJetL2 P 0 => y (idx i)) (hlowerId (eigenvalue • lower))
  refine ⟨u, v, hrep, rfl, ?_⟩
  have happend (a : Fin 3) :
      Fin.append (Fin.elim0 : Fin 0 → Fin 3) (fun _ : Fin 2 => a) = fun _ => a := by
    funext k
    fin_cases k <;> rfl
  have hsnoc (a : Fin 3) :
      Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin 3) a) a = fun _ : Fin 2 => a := by
    funext k
    fin_cases k <;> rfl
  unfold has_hm_angular_image
  intros
  try
    have hj := Nat.eq_zero_of_le_zero (show _ ≤ 0 from by assumption)
    subst_vars
  try
    have hj : (‹Fin 1› : Fin 1) = 0 := Subsingleton.elim _ _
    subst_vars
  try
    have ha : ‹Fin 0 → Fin 3› = (Fin.elim0 : Fin 0 → Fin 3) :=
      funext fun k => Fin.elim0 k
    subst_vars
  have hchart := hgraph (‹Fin P.count›)
  filter_upwards [hchart] with x hx
  try intro _
  simpa only [happend, hsnoc, hscaledValue, diag, value, idx, u, sub_eq_add_neg,
    neg_add, add_comm] using hx.symm

end

end Schauder
