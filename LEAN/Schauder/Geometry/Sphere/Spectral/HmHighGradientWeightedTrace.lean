import Schauder.Geometry.Sphere.Jets.HmProjectedHomogeneousGradientTrace
import Schauder.Geometry.Sphere.Polynomials.HmScalarHarmonicTraceEigenvalue
import Schauder.Geometry.Sphere.Jacobi.HmAngularChartTrace
import Schauder.Geometry.Sphere.Jets.HmProjectedAmbientFieldSecondChartJet
import Schauder.Geometry.Sphere.Jets.HmProjectedGradientAmbientTraceCorrection
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace Schauder

open Bundle Manifold Module TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix

private theorem hm_real_minSmoothness_le_two : minSmoothness ℝ 2 ≤ 2 := by
  have h : IsRCLikeNormedField ℝ := by
    first
    | infer_instance
    | exact ⟨inferInstance⟩
    | exact ⟨inferInstance, rfl⟩
    | exact ⟨⟨inferInstance, rfl⟩⟩
    | exact ⟨inferInstance, fun _ => rfl⟩
    | exact ⟨ℝ, inferInstance, ⟨RingEquiv.refl ℝ, isometry_id⟩⟩
    | exact Or.inl ⟨RingEquiv.refl ℝ, isometry_id⟩
  norm_num [minSmoothness, h]

/-- Differentiating the scalar ambient trace and commuting mixed derivatives
gives the vanishing ambient trace of the coordinate gradient. -/
private theorem hm_ambient_gradient_trace_zero
    (F : Vec 3 → ℝ) (G : Vec 3 → Vec 3)
    (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 2 G)
    (hcoord : ∀ x (k : Fin 3),
      G x k = fderiv ℝ F x (EuclideanSpace.single k 1))
    (htrace : ∀ x : Vec 3, (∑ b : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ F y (EuclideanSpace.single b 1))
        x (EuclideanSpace.single b 1)) = 0)
    (x : Vec 3) :
    (∑ b : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ G y (EuclideanSpace.single b 1))
        x (EuclideanSpace.single b 1)) = 0 := by
  let e : Fin 3 → Vec 3 := fun b => EuclideanSpace.single b 1
  let D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (v : Vec 3) (f : Vec 3 → E) : Vec 3 → E :=
    fun y => fderiv ℝ f y v
  have hEval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Vec 3 → E} {y : Vec 3} (hf : DifferentiableAt ℝ (fderiv ℝ f) y)
      (v : Vec 3) :
      HasFDerivAt (D v f)
        ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ f) y)) y :=
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp y hf.hasFDerivAt
  have hComm {f : Vec 3 → ℝ} (hf : ContDiff ℝ 2 f) (v w : Vec 3) :
      D v (D w f) = D w (D v f) := by
    have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by decide)
    funext y
    have hSym : IsSymmSndFDerivAt ℝ f y :=
      hf.contDiffAt.isSymmSndFDerivAt hm_real_minSmoothness_le_two
    have hy := hf'.differentiable (by decide) y
    change fderiv ℝ (D w f) y v = fderiv ℝ (D v f) y w
    rw [(hEval hy w).fderiv, (hEval hy v).fderiv]
    exact hSym v w
  have hF' : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by decide)
  have hDF (v : Vec 3) : ContDiff ℝ 2 (D v F) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hF'
  let T (b : Fin 3) := D (e b) (D (e b) F)
  have hT (b : Fin 3) : DifferentiableAt ℝ (T b) x := by
    have h : ContDiff ℝ 1 (fderiv ℝ (D (e b) F)) :=
      (hDF (e b)).fderiv_right (by decide)
    exact (hEval (h.differentiable (by decide) x) (e b)).differentiableAt
  have hDifferentiated (k : Fin 3) : (∑ b : Fin 3, D (e k) (T b) x) = 0 := by
    have hz : (fun y => T 0 y + T 1 y + T 2 y) = fun _ : Vec 3 => (0 : ℝ) := by
      funext y
      simpa only [Fin.sum_univ_three] using htrace y
    have hd := congrArg (fun L : Vec 3 →L[ℝ] ℝ => L (e k))
      (((hT 0).hasFDerivAt.add (hT 1).hasFDerivAt).add (hT 2).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => T 0 y + T 1 y + T 2 y) x (e k) =
      D (e k) (T 0) x + D (e k) (T 1) x + D (e k) (T 2) x at hd
    rw [hz] at hd
    change fderiv ℝ (Function.const (Vec 3) (0 : ℝ)) x (e k) = _ at hd
    rw [fderiv_const] at hd
    change (0 : ℝ) = _ at hd
    simpa only [Fin.sum_univ_three] using hd.symm
  have hProj (k : Fin 3) {g : Vec 3 → Vec 3} {y : Vec 3}
      (hg : DifferentiableAt ℝ g y) (v : Vec 3) :
      D v (fun z => g z k) y = D v g y k := by
    let coord : Vec 3 →L[ℝ] ℝ := EuclideanSpace.proj k
    change fderiv ℝ (coord ∘ g) y v = coord (fderiv ℝ g y v)
    have hc := coord.hasFDerivAt.comp y hg.hasFDerivAt
    exact congrArg (fun L : Vec 3 →L[ℝ] ℝ => L v) hc.fderiv
  have hG' : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by decide)
  have hGd : Differentiable ℝ G := hG.differentiable (by decide)
  change (∑ b : Fin 3, D (e b) (D (e b) G) x) = 0
  ext k
  change (EuclideanSpace.proj k) (∑ b : Fin 3, D (e b) (D (e b) G) x) =
    (EuclideanSpace.proj k) 0
  rw [map_sum, map_zero]
  calc
    _ = ∑ b : Fin 3, D (e k) (T b) x := by
      apply Finset.sum_congr rfl
      intro b _
      have hDb : (fun y => D (e b) G y k) = D (e b) (D (e k) F) := by
        funext y
        rw [← hProj k (hGd y) (e b)]
        exact congrArg (fun f : Vec 3 → ℝ => D (e b) f y)
          (funext fun z => hcoord z k)
      have hDbG := (hEval (hG'.differentiable (by decide) x) (e b)).differentiableAt
      change D (e b) (D (e b) G) x k = D (e k) (T b) x
      rw [← hProj k hDbG (e b), hDb,
        hComm (hF.of_le (by decide)) (e b) (e k),
        hComm (hDF (e b)) (e b) (e k)]
    _ = 0 := hDifferentiated k

set_option maxHeartbeats 2000000 in
/-- The stored shifted trace on a polynomial gradient mode has eigenvalue d(d+1) - 2. -/
theorem LinkAtlas.hm_high_gradient_weighted_trace_eigenvalue
    (P : LinkAtlas 2 hmSphere) (d : ℕ) (hd : 2 ≤ d)
    (B : MvPolynomial (Fin 3) ℝ) (hB : B.IsHomogeneous d) :
    let F : Vec 3 → ℝ := fun x => MvPolynomial.eval (fun b : Fin 3 => x b) B
    let e : Fin 3 → Vec 3 := fun b => EuclideanSpace.single b 1
    (∀ x : Vec 3, (∑ b : Fin 3,
      fderiv ℝ (fun y : Vec 3 => fderiv ℝ F y (e b)) x (e b)) = 0) →
    let u : hmSphere → Vec 3 := fun θ =>
      hmTangentProjection θ (WithLp.toLp 2 (fun b : Fin 3 => fderiv ℝ F θ.val (e b)))
    ∀ (i : Fin P.count) (p : Vec 2), p ∈ P.integrationCell i →
      let v := hmWeightedJet P (s := 2) u ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ p;
      -(∑ b : Fin 3,
        hmWeightedJet P (s := 2) u ⟨⟨2, by decide⟩, (i, fun _ => b)⟩ p) - v =
        ((d : ℝ) * ((d : ℝ) + 1) - 2) • v := by
  classical
  intro F e htrace u i p hp value
  let j : ℕ := d - 1
  let ip : Vec 3 → Vec 3 → ℝ := @inner ℝ (Vec 3) _
  let G : Vec 3 → Vec 3 := fun y =>
    ∑ b : Fin 3, fderiv ℝ F y (e b) • e b
  have hpoly (A : MvPolynomial (Fin 3) ℝ) :
      ContDiff ℝ 3 (fun y : Vec 3 => MvPolynomial.eval (fun b : Fin 3 => y b) A) := by
    induction A using MvPolynomial.induction_on with
    | C r => simpa only [MvPolynomial.eval_C] using
        (contDiff_const : ContDiff ℝ 3 (fun _ : Vec 3 => r))
    | add A C hA hC => simpa only [map_add] using hA.add hC
    | mul_X A b hA =>
        let coord : Vec 3 →L[ℝ] ℝ := EuclideanSpace.proj b
        have hb : ContDiff ℝ 3 (fun y : Vec 3 => y b) := by
          change ContDiff ℝ 3 (⇑coord)
          exact coord.contDiff
        simpa only [map_mul, MvPolynomial.eval_X] using hA.mul hb
  have hF : ContDiff ℝ 3 F := hpoly B
  have hF' : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by decide)
  have hFd : Differentiable ℝ F := hF.differentiable (by decide)
  have hF'd : Differentiable ℝ (fderiv ℝ F) := hF'.differentiable (by decide)
  have hG : ContDiff ℝ 2 G := by
    have hb (b : Fin 3) : ContDiff ℝ 2 (fun y : Vec 3 => fderiv ℝ F y (e b) • e b) :=
      ((ContinuousLinearMap.apply ℝ ℝ (e b)).contDiff.comp hF').smul contDiff_const
    change ContDiff ℝ 2 (fun y : Vec 3 => ∑ b : Fin 3, fderiv ℝ F y (e b) • e b)
    simpa only [Fin.sum_univ_three] using ((hb 0).add (hb 1)).add (hb 2)
  have hGd : Differentiable ℝ G := hG.differentiable (by decide)
  have hcoord (y : Vec 3) (k : Fin 3) : G y k = fderiv ℝ F y (e k) := by
    change (EuclideanSpace.proj k) (∑ b : Fin 3, fderiv ℝ F y (e b) • e b) = _
    rw [map_sum]
    fin_cases k <;>
      simp (disch := decide) [Fin.sum_univ_three, e, EuclideanSpace.proj,
        PiLp.smul_apply]
  have hExpand (v : Vec 3) : (∑ b : Fin 3, v b • e b) = v := by
    ext k
    change (∑ b : Fin 3, v b • e b) k = v k
    fin_cases k <;>
      simp (disch := decide) [Fin.sum_univ_three, e, PiLp.add_apply, PiLp.smul_apply]
  have hGrad (y v : Vec 3) : ip v (G y) = fderiv ℝ F y v := by
    calc
      _ = ip (∑ b : Fin 3, v b • e b) (G y) :=
        congrArg (fun w => ip w (G y)) (hExpand v).symm
      _ = fderiv ℝ F y (∑ b : Fin 3, v b • e b) := by
        simp only [ip, sum_inner, real_inner_smul_left, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hb : ip (e b) (G y) = G y b := by
          simp [ip, e, EuclideanSpace.inner_single_left]
        exact congrArg (fun r : ℝ => v b * r) (hb.trans (hcoord y b))
      _ = _ := congrArg (fderiv ℝ F y) (hExpand v)
  have hGrad' (y v w : Vec 3) :
      ip w (fderiv ℝ G y v) = fderiv ℝ (fderiv ℝ F) y v w := by
    let L : Vec 3 →L[ℝ] ℝ := innerSL ℝ w
    have h₁ := L.hasFDerivAt.comp y (hGd y).hasFDerivAt
    have h₂ := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y (hF'd y).hasFDerivAt
    have heq : (⇑L ∘ G) = (fun z => fderiv ℝ F z w) :=
      funext fun z => hGrad z w
    rw [heq] at h₁
    exact congrArg (fun A : Vec 3 →L[ℝ] ℝ => A v) (h₁.unique h₂)
  have hSym (y v w : Vec 3) :
      ip (fderiv ℝ G y v) w = ip v (fderiv ℝ G y w) := by
    have hs : IsSymmSndFDerivAt ℝ F y :=
      (hF.of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide)).contDiffAt.isSymmSndFDerivAt
        hm_real_minSmoothness_le_two
    rw [show ip (fderiv ℝ G y v) w = ip w (fderiv ℝ G y v) from
      real_inner_comm _ _, hGrad', hGrad']
    exact hs v w

  have hFhom (t : ℝ) (y : Vec 3) : F (t • y) = t ^ d * F y := by
    have hsum (z : Vec 3) :
        F z = ∑ m ∈ B.support, B.coeff m * m.prod (fun b n => z b ^ n) := by
      change MvPolynomial.eval (fun b : Fin 3 => z b) B = _
      calc
        _ = MvPolynomial.eval (fun b : Fin 3 => z b)
            (∑ m ∈ B.support, MvPolynomial.monomial m (B.coeff m)) :=
          congrArg (MvPolynomial.eval (fun b : Fin 3 => z b)) B.as_sum
        _ = _ := by simp only [map_sum, MvPolynomial.eval_monomial]
    rw [hsum, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : m.sum (fun _ n => n) = d := by
      have hw := hB (MvPolynomial.mem_support_iff.mp hm)
      first
      | simpa [Finsupp.weight_apply, Finsupp.sum] using hw
      | simpa [Finsupp.weight, Finsupp.sum] using hw
    simp only [Finsupp.prod, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    rw [← hdeg]
    change B.coeff m * ((∏ b ∈ m.support, t ^ m b) *
      ∏ b ∈ m.support, y b ^ m b) = _
    have hpow (s : Finset (Fin 3)) : (∏ b ∈ s, t ^ m b) = t ^ (∑ b ∈ s, m b) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]
      | insert b s hb ih =>
          rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, pow_add]
    rw [hpow]
    change B.coeff m * (t ^ (∑ b ∈ m.support, m b) * _) =
      t ^ (∑ b ∈ m.support, m b) * (B.coeff m * _)
    ring
  have hj : j + 1 = d := Nat.sub_add_cancel (by omega)
  have hGhom (t : ℝ) (ht : 0 < t) (y : Vec 3) : G (t • y) = t ^ j • G y := by
    let A : Vec 3 →L[ℝ] Vec 3 := t • ContinuousLinearMap.id ℝ (Vec 3)
    have h₁ : HasFDerivAt (F ∘ A) ((fderiv ℝ F (t • y)).comp A) y :=
      (hFd (A y)).hasFDerivAt.comp y A.hasFDerivAt
    have h₂ := (hFd y).hasFDerivAt.const_smul (t ^ d)
    have heq : (F ∘ A) = (fun z => t ^ d • F z) := funext (hFhom t)
    rw [heq] at h₁
    have hder (v : Vec 3) :
        t * fderiv ℝ F (t • y) v = t ^ d * fderiv ℝ F y v := by
      have h := congrArg (fun M : Vec 3 →L[ℝ] ℝ => M v) (h₁.unique h₂)
      simpa only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] using h
    ext k
    change G (t • y) k = (t ^ j • G y) k
    rw [PiLp.smul_apply, smul_eq_mul, hcoord, hcoord]
    apply mul_left_cancel₀ ht.ne'
    rw [hder, ← hj, pow_succ]
    ring

  let x := P.param i
  let θ := x p
  let z : Vec 3 := θ.val
  let E (a : Fin 2) := linkChartVector x a p
  let v (a : Fin 3) := hmTangentProjection θ (e a)
  let W (y : Vec 3) := G y - ip (G y) y • y
  let S (y : Vec 3) := ip (G y) y
  let Q (η : hmSphere) : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := hmTangentProjection η
      map_add' := by
        intro a b
        simp only [hmTangentProjection, inner_add_left, add_smul]
        abel
      map_smul' := by
        intro r a
        change hmTangentProjection η (r • a) = r • hmTangentProjection η a
        simp only [hmTangentProjection, real_inner_smul_left, smul_sub, smul_smul] }
  have hsphere (η : hmSphere) : ‖η.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp η.property
  have hz : ip z z = 1 := by
    change @inner ℝ (Vec 3) _ z z = 1
    rw [real_inner_self_eq_norm_sq, hsphere θ, one_pow]
  have htan (η : hmSphere) (a : Vec 3) : ip (Q η a) η.val = 0 := by
    have hη : ip η.val η.val = 1 := by
      change @inner ℝ (Vec 3) _ η.val η.val = 1
      rw [real_inner_self_eq_norm_sq, hsphere η, one_pow]
    change ip (a - ip a η.val • η.val) η.val = 0
    calc
      _ = ip a η.val - ip a η.val * ip η.val η.val := by
        simp only [ip, inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [hη, mul_one, sub_self]
  have hfix (η : hmSphere) (a : Vec 3) (ha : ip a η.val = 0) : Q η a = a := by
    change a - ip a η.val • η.val = a
    rw [ha, zero_smul, sub_zero]
  have hu : u = fun η => hmTangentProjection η (W η.val) := by
    funext η
    have hη : G η.val = WithLp.toLp 2 (fun b : Fin 3 => fderiv ℝ F η.val (e b)) := by
      ext b
      exact hcoord η.val b
    change Q η (WithLp.toLp 2 (fun b : Fin 3 => fderiv ℝ F η.val (e b))) =
      Q η (Q η (G η.val))
    rw [← hη, hfix η _ (htan η _)]
  have hu₀ : u θ = W z := by
    rw [hu]
    exact hfix θ _ (htan θ _)

  have hS : ContDiff ℝ 2 S := by
    first
    | exact hG.inner contDiff_id
    | exact hG.inner ℝ contDiff_id
  have hW : ContDiff ℝ 2 W := hG.sub (hS.smul contDiff_id)
  have hW' : ContDiff ℝ 1 (fderiv ℝ W) := hW.fderiv_right (by decide)
  let D := fderiv ℝ W z
  let H := fderiv ℝ (fderiv ℝ W) z
  have hDtan (w : Vec 3) (hw : ip w z = 0) : ip (D w) z = -ip (W z) w := by
    let L : Vec 3 →L[ℝ] Vec 3 →L[ℝ] ℝ := innerSL ℝ
    have hS₁ := (L.hasFDerivAt.comp z (hGd z).hasFDerivAt).clm_apply
      (hasFDerivAt_id z)
    have hS₂ : fderiv ℝ S z w = ip (G z) w + ip (fderiv ℝ G z w) z :=
      congrArg (fun M : Vec 3 →L[ℝ] ℝ => M w) hS₁.fderiv
    have hW₁ := (hGd z).hasFDerivAt.sub
      (((hS.differentiable (by decide)) z).hasFDerivAt.smul (hasFDerivAt_id z))
    have hW₂ : D w = fderiv ℝ G z w - (S z • w + fderiv ℝ S z w • z) :=
      congrArg (fun M : Vec 3 →L[ℝ] Vec 3 => M w) hW₁.fderiv
    have hw' : ip z w = 0 := (real_inner_comm w z).trans hw
    have hWpair : ip (W z) w = ip (G z) w := by
      change ip (G z - S z • z) w = _
      calc
        _ = ip (G z) w - S z * ip z w := by
          simp only [ip, inner_sub_left, real_inner_smul_left]
        _ = _ := by rw [hw', mul_zero, sub_zero]
    rw [hW₂, hWpair]
    calc
      _ = ip (fderiv ℝ G z w) z - (S z * ip w z + fderiv ℝ S z w * ip z z) := by
        simp only [ip, inner_sub_left, inner_add_left, real_inner_smul_left]
      _ = _ := by
        rw [hw, hz, mul_zero, mul_one, zero_add, hS₂]
        ring

  -- Compare the two contractions using the inverse-Gram coordinates of
  -- each projected ambient basis vector in the chart frame.
  have hrad (a : Fin 2) : ip z (E a) = 0 :=
    P.inner_chartDerivative_radial_eq_zero hsphere hp.1 (EuclideanSpace.single a 1)
  have hErad (a : Fin 2) : ip (E a) z = 0 := (real_inner_comm z (E a)).trans (hrad a)
  have hframe (a : Fin 3) :
      (∑ b : Fin 2, projectedChartCoeff x p b a • E b) = v a := by
    let Z (q : Vec 2) : Vec 3 := (x q).val
    let J := fderiv ℝ Z p
    let K := fderiv ℝ (fun q : ℝ × Vec 2 => q.1 • Z q.2) (1, p)
    have hKinj : Function.Injective K := P.injective_fderiv_coneChart hsphere hp.1
    have hdim : Module.finrank ℝ (ℝ × Vec 2) = Module.finrank ℝ (Vec 3) := by
      norm_num [Vec, Module.finrank_prod]
    have hKsurj : Function.Surjective K := by
      change Function.Surjective K.toLinearMap
      have hrange : K.toLinearMap.range = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hKinj, hdim]
      exact LinearMap.range_eq_top.mp hrange
    obtain ⟨⟨r, t⟩, ht⟩ := hKsurj (v a)
    have ht' : v a = r • z + J t :=
      ht.symm.trans (P.fderiv_coneChart_apply hp.1 r t)
    have hJrad : ip (J t) z = 0 :=
      (real_inner_comm _ _).trans (P.inner_chartDerivative_radial_eq_zero hsphere hp.1 t)
    have hr : r = 0 := by
      calc
        r = r * ip z z + ip (J t) z := by rw [hz, hJrad, mul_one, add_zero]
        _ = ip (r • z + J t) z := by
          simp only [ip, inner_add_left, real_inner_smul_left]
        _ = ip (v a) z := congrArg (fun w : Vec 3 => ip w z) ht'.symm
        _ = 0 := htan θ (e a)
    have hJ : v a = J t := by simpa only [hr, zero_smul, zero_add] using ht'
    letI := P.chartedSpace
    letI := P.isManifold
    let I := modelWithCornersSelf ℝ (Vec 2)
    letI : Bundle.RiemannianBundle (fun η : hmSphere => TangentSpace I η) :=
      ⟨P.inducedMetric.toRiemannianMetric⟩
    letI := Bundle.instIsContMDiffRiemannianBundle P.inducedMetric
    let A := ((P.mdifferentiable_param i).mfderiv hp.1).toLinearEquiv
    let f : Basis (Fin 2) ℝ (TangentSpace I θ) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map A
    let ξ : TangentSpace I θ := A t
    have hf (b : Fin 2) : f b = P.coordinateField i b θ := by
      change mfderiv I I x p ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis b) = _
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact (P.coordinateField_param hp.1 b).symm
    have hGram : Matrix.gram ℝ f = linkChartMetric x p := by
      ext b c
      change @inner ℝ (TangentSpace I θ) _ (f b) (f c) = _
      rw [hf b, hf c]
      change @inner ℝ (TangentSpace I ((P.param i) p)) _
        (P.coordinateField i b ((P.param i) p)) (P.coordinateField i c ((P.param i) p)) = _
      rw [P.coordinateField_param hp.1 b, P.coordinateField_param hp.1 c]
      exact P.inducedMetric_chart hp.1 b c
    let M : TangentSpace I θ →ₗ[ℝ] Vec 3 := J.toLinearMap.comp A.symm.toLinearMap
    have hMf (b : Fin 2) : M (f b) = E b := by
      let w : Vec 2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis b
      change J (A.symm (A w)) = E b
      calc
        _ = J w := congrArg (fun y : Vec 2 => J y) (A.symm_apply_apply w)
        _ = E b := by
          dsimp only [w]
          rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] <;> rfl
    have hMξ : M ξ = v a :=
      (congrArg (fun w : Vec 2 => J w) (A.symm_apply_apply t)).trans hJ.symm
    have hrepr : (∑ b : Fin 2, f.repr ξ b • E b) = v a := by
      have h := congrArg M (f.sum_repr ξ)
      change M (∑ b : Fin 2, f.repr ξ b • f b) = M ξ at h
      simpa only [map_sum, map_smul, hMf, hMξ] using h
    have hpair (b : Fin 2) : @inner ℝ (TangentSpace I θ) _ (f b) ξ = ip (E b) (v a) := by
      have hbc (c : Fin 2) :
          @inner ℝ (TangentSpace I θ) _ (f b) (f c) = ip (E b) (E c) := by
        change Matrix.gram ℝ f b c = linkChartMetric x p b c
        rw [hGram]
      calc
        _ = @inner ℝ (TangentSpace I θ) _ (f b) (∑ c : Fin 2, f.repr ξ c • f c) :=
          congrArg (@inner ℝ (TangentSpace I θ) _ (f b)) (f.sum_repr ξ).symm
        _ = ip (E b) (∑ c : Fin 2, f.repr ξ c • E c) := by
          simp only [ip, inner_sum, real_inner_smul_right, hbc]
        _ = _ := congrArg (ip (E b)) hrepr
    have hcoeff (b : Fin 2) : f.repr ξ b = projectedChartCoeff x p b a := by
      have h := congrFun (basis_repr_eq_inverse_gram_mulVec f ξ) b
      rw [hGram] at h
      change _ = ∑ c, (linkChartMetric x p)⁻¹ b c *
        @inner ℝ (TangentSpace I θ) _ (f c) ξ at h
      rw [h]
      simp only [hpair]
      have hvpair (c : Fin 2) : ip (E c) (v a) = ip (E c) (e a) := by
        change ip (E c) (e a - ip (e a) z • z) = _
        calc
          _ = ip (E c) (e a) - ip (e a) z * ip (E c) z := by
            simp only [ip, inner_sub_right, real_inner_smul_right]
          _ = _ := by rw [hErad c, mul_zero, sub_zero]
      simp only [hvpair]
      simpa [projectedChartCoeff, ip, e, E, real_inner_comm]
    simpa only [hcoeff] using hrepr

  let k (a b : Vec 3) : Vec 3 :=
    Q θ (H a b) - ip a b • Q θ (D z) + ip (W z) b • a
  let T : Vec 3 →ₗ[ℝ] Vec 3 →ₗ[ℝ] Vec 3 :=
    LinearMap.mk₂ ℝ k
      (by
        intro a a' b
        simp only [k, map_add, ContinuousLinearMap.add_apply, ip, inner_add_left,
          add_smul, smul_add]
        abel)
      (by
        intro c a b
        simp only [k, map_smul, ContinuousLinearMap.smul_apply, ip, real_inner_smul_left]
        module)
      (by
        intro a b b'
        simp only [k, map_add, ip, inner_add_right, add_smul]
        abel)
      (by
        intro c a b
        simp only [k, map_smul, ip, real_inner_smul_right]
        module)
  have hjet (a b : Fin 2) :
      hmChartJet x u 2 p ![a, b] = T (E a) (E b) := by
    rw [hu]
    have h := P.hmChartJet_two_projectedAmbientField W hW i p hp.1 a b
    change hmChartJet x (fun η => hmTangentProjection η (W η.val)) 2 p ![a, b] =
      Q θ (H (E a) (E b)) - ip (E a) (E b) • Q θ (D z) -
        ip (D (E b)) z • E a - (ip (D (E a)) z + ip (W z) (E a)) • E b at h
    rw [h, hDtan (E a) (hErad a), hDtan (E b) (hErad b)]
    change _ = k (E a) (E b)
    simp only [k, neg_add_cancel, zero_smul, sub_zero, neg_smul, sub_neg_eq_add]
  have hcontract :
      (∑ I₀ : Fin 2 → Fin 2, (linkChartMetric x p)⁻¹ (I₀ 0) (I₀ 1) •
        hmChartJet x u 2 p I₀) = ∑ a : Fin 3, T (v a) (v a) := by
    have hj₀ (I₀ : Fin 2 → Fin 2) :
        hmChartJet x u 2 p I₀ = T (E (I₀ 0)) (E (I₀ 1)) := by
      have hI : (![I₀ 0, I₀ 1] : Fin 2 → Fin 2) = I₀ := by
        funext b
        fin_cases b <;> rfl
      simpa only [hI] using hjet (I₀ 0) (I₀ 1)
    have hdouble (a : Fin 3) : T (v a) (v a) =
        ∑ I₀ : Fin 2 → Fin 2, (projectedChartCoeff x p (I₀ 0) a *
          projectedChartCoeff x p (I₀ 1) a) • T (E (I₀ 0)) (E (I₀ 1)) := by
      let coeff (b : Fin 2) := projectedChartCoeff x p b a
      rw [← hframe a]
      have hexpand :
          T (∑ b : Fin 2, coeff b • E b) (∑ c : Fin 2, coeff c • E c) =
            ∑ b : Fin 2, ∑ c : Fin 2, (coeff b * coeff c) • T (E b) (E c) := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [mul_comm (coeff c) (coeff b)]
      rw [hexpand]
      let A : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
        { toFun := fun I₀ => (I₀ 0, I₀ 1)
          invFun := fun bc => ![bc.1, bc.2]
          left_inv := by intro I₀; funext b; fin_cases b <;> rfl
          right_inv := by rintro ⟨b, c⟩; rfl }
      let summand (bc : Fin 2 × Fin 2) : Vec 3 :=
        (coeff bc.1 * coeff bc.2) • T (E bc.1) (E bc.2)
      symm
      calc
        _ = ∑ I₀ : Fin 2 → Fin 2, summand (A I₀) := by
          refine Finset.sum_congr rfl fun I₀ _ => ?_
          rfl
        _ = ∑ bc : Fin 2 × Fin 2, summand bc := A.sum_comp summand
        _ = ∑ b : Fin 2, ∑ c : Fin 2, (coeff b * coeff c) • T (E b) (E c) :=
          Fintype.sum_prod_type summand
    calc
      _ = ∑ I₀ : Fin 2 → Fin 2, ∑ a : Fin 3,
          (projectedChartCoeff x p (I₀ 0) a * projectedChartCoeff x p (I₀ 1) a) •
            T (E (I₀ 0)) (E (I₀ 1)) := by
        refine Finset.sum_congr rfl fun I₀ _ => ?_
        rw [hj₀ I₀, ← Finset.sum_smul, P.sum_projectedChartCoeff_mul hp.1 (I₀ 0) (I₀ 1)]
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => (hdouble a).symm

  -- The radial split leaves a two-dimensional tangent trace. The
  -- projected frame also reconstructs the first-order term in the trace.
  let L : Vec 3 →ₗ[ℝ] Vec 3 →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ ip
      (by intro a b c; exact inner_add_left _ _ _)
      (by intro r a b; exact real_inner_smul_left _ _ _)
      (by intro a b c; exact inner_add_right _ _ _)
      (by intro r a b; exact real_inner_smul_right _ _ _)
  have hnormTrace : (∑ a : Fin 3, ip (v a) (v a)) = 2 := by
    have h := hm_sum_bilinear_tangentProjection_add_radial θ L
    change (∑ a : Fin 3, ip (v a) (v a)) + ip z z = ∑ a : Fin 3, ip (e a) (e a) at h
    have he (a : Fin 3) : ip (e a) (e a) = 1 := by
      simp [ip, e, EuclideanSpace.inner_single_left]
    have heSum : (∑ a : Fin 3, ip (e a) (e a)) = 3 := by
      norm_num [Fin.sum_univ_three, he]
    rw [hz, heSum] at h
    calc
      _ = (3 : ℝ) - 1 := eq_sub_of_add_eq h
      _ = 2 := by norm_num
  have hWfixed : Q θ (W z) = W z := by
    apply hfix θ (W z)
    exact htan θ (G z)
  have hreconstruct : (∑ a : Fin 3, ip (W z) (v a) • v a) = W z := by
    have h := sum_inner_hmTangentProjection_single_smul θ (W z)
    change (∑ a : Fin 3, ip (v a) (W z) • v a) = Q θ (W z) at h
    rw [hWfixed] at h
    simpa only [show ∀ a, ip (W z) (v a) = ip (v a) (W z) from
      fun a => real_inner_comm _ _] using h
  have hHeval (w : Vec 3) :
      fderiv ℝ (fun y => fderiv ℝ W y w) z w = H w w := by
    let eval : (Vec 3 →L[ℝ] Vec 3) →L[ℝ] Vec 3 :=
      ContinuousLinearMap.apply ℝ (Vec 3) w
    have hd : HasFDerivAt (fun y => fderiv ℝ W y w) (eval.comp H) z :=
      eval.hasFDerivAt.comp z ((hW'.differentiable (by decide)) z).hasFDerivAt
    have h := congrArg (fun M : Vec 3 →L[ℝ] Vec 3 => M w) hd.fderiv
    change fderiv ℝ (fun y => fderiv ℝ W y w) z w = H w w at h
    exact h
  let projectedTrace (A : Vec 3 → Vec 3) : Vec 3 :=
    ∑ a : Fin 3, Q θ (fderiv ℝ (fderiv ℝ A) z (v a) (v a))
  have hsumT : (∑ a : Fin 3, T (v a) (v a)) =
      projectedTrace W - (2 : ℝ) • Q θ (D z) + W z := by
    change (∑ a : Fin 3, k (v a) (v a)) = _
    simp only [k, projectedTrace, H, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hnormTrace, hreconstruct]
  have hCorrection : projectedTrace W =
      projectedTrace G - (2 * (d : ℝ)) • W z :=
    hm_projected_gradient_ambient_trace_correction F G
      (hF.of_le (by decide)) hG hFhom hGrad θ
  have hChartTrace :
      (∑ I₀ : Fin 2 → Fin 2, (linkChartMetric x p)⁻¹ (I₀ 0) (I₀ 1) •
        hmChartJet x u 2 p I₀) =
      (projectedTrace G - (2 * (d : ℝ)) • W z) -
        (2 : ℝ) • Q θ (D z) + W z := by
    rw [hcontract, hsumT, hCorrection]

  -- Differentiate the scalar harmonic trace identity to eliminate the
  -- unprojected ambient trace of the gradient.
  have hAmbient := hm_ambient_gradient_trace_zero F G hF hG hcoord htrace z
  have hTraceForm :
      Q θ ((∑ a : Fin 3, fderiv ℝ (fun y => fderiv ℝ W y (v a)) z (v a)) -
        (2 : ℝ) • D z) + W z =
      (projectedTrace G - (2 * (d : ℝ)) • W z) -
        (2 : ℝ) • Q θ (D z) + W z := by
    rw [← hCorrection]
    simp only [hHeval, H, map_sub, map_smul, map_sum, projectedTrace]
  have hjcast : (j : ℝ) + 1 = (d : ℝ) := by
    exact_mod_cast hj
  have hjcast₂ : (j : ℝ) + 2 = (d : ℝ) + 1 := by linarith only [hjcast]
  have hAmbientReduction :
      (projectedTrace G - (2 * (d : ℝ)) • W z) -
        (2 : ℝ) • Q θ (D z) + W z =
      (1 - (d : ℝ) * ((d : ℝ) + 1)) • W z := by
    have h := hm_projected_homogeneous_gradient_trace j G hG hGhom hSym θ
    change Q θ ((∑ a : Fin 3, fderiv ℝ (fun y => fderiv ℝ W y (v a)) z (v a)) -
        (2 : ℝ) • D z) + W z =
      Q θ (∑ a : Fin 3, fderiv ℝ (fun y => fderiv ℝ G y (e a)) z (e a)) -
        (((j : ℝ) + 1) * ((j : ℝ) + 2) - 1) • W z at h
    rw [hAmbient, map_zero, zero_sub, hjcast, hjcast₂, ← neg_smul, neg_sub] at h
    exact hTraceForm.symm.trans h
  have hrough :
      (∑ I₀ : Fin 2 → Fin 2, (linkChartMetric x p)⁻¹ (I₀ 0) (I₀ 1) •
        hmChartJet x u 2 p I₀) =
      (1 - (d : ℝ) * ((d : ℝ) + 1)) • u θ := by
    rw [hu₀]
    exact hChartTrace.trans hAmbientReduction

  let roughMultiplier : ℝ := 1 - (d : ℝ) * ((d : ℝ) + 1)
  let graphMultiplier : ℝ := (d : ℝ) * ((d : ℝ) + 1) - 2
  have hshift : -roughMultiplier - 1 = graphMultiplier := by
    dsimp only [roughMultiplier, graphMultiplier]
    ring
  have hgraph :
      -(∑ I₀ : Fin 2 → Fin 2, (linkChartMetric x p)⁻¹ (I₀ 0) (I₀ 1) •
        hmChartJet x u 2 p I₀) - u θ = graphMultiplier • u θ := by
    rw [hrough]
    change -(roughMultiplier • u θ) - u θ = _
    calc
      _ = (-roughMultiplier) • u θ - (1 : ℝ) • u θ := by
        rw [neg_smul, one_smul]
      _ = _ := by rw [← sub_smul, hshift]

  -- Transport the graph identity by the common weight on the cell.
  -- Outside the cell both weighted jet orders vanish by their indicators.
  have htransport (q : Vec 2)
      (hqgraph : q ∈ P.integrationCell i →
        -(∑ I₀ : Fin 2 → Fin 2, (linkChartMetric x q)⁻¹ (I₀ 0) (I₀ 1) •
          hmChartJet x u 2 q I₀) - u (x q) = graphMultiplier • u (x q)) :
      -(∑ a : Fin 3, hmWeightedJet P (s := 2) u
        ⟨⟨2, by decide⟩, (i, fun _ => a)⟩ q) -
        hmWeightedJet P (s := 2) u ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ q =
        graphMultiplier •
          hmWeightedJet P (s := 2) u ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ q := by
    by_cases hq : q ∈ P.integrationCell i
    · let weight := Real.sqrt (Real.sqrt (linkChartMetric x q).det)
      have htwo := P.sum_hmWeightedJet_two (s := 2) (le_refl 2) u hq
      change _ = weight • (∑ I₀ : Fin 2 → Fin 2,
        (linkChartMetric x q)⁻¹ (I₀ 0) (I₀ 1) • hmChartJet x u 2 q I₀) at htwo
      have hzero :
          hmWeightedJet P (s := 2) u ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ q =
            weight • u (x q) := by
        dsimp only [hmWeightedJet]
        simp only [Set.indicator_of_mem hq, Finset.univ_eq_empty,
          Finset.prod_empty, one_smul, hmChartJet]
        refine congrArg (fun w : Vec 3 => weight • w) ?_
        refine Finset.sum_eq_single (fun j => Fin.elim0 j) ?_ ?_
        · intro I _ hI
          exfalso
          apply hI
          funext j
          exact Fin.elim0 j
        · intro hI
          exact (hI (Finset.mem_univ _)).elim
      rw [htwo, hzero, ← smul_neg, ← smul_sub, hqgraph hq,
        smul_comm weight graphMultiplier]
    · simp [hmWeightedJet, hq]
  exact htransport p (fun _ => hgraph)

end Schauder
