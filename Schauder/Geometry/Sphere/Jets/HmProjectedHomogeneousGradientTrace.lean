import Schauder.Geometry.Sphere.Jacobi.HmTangentTraceSplit
import Schauder.Geometry.Sphere.Jets.HmProjectedFrameReconstruction
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Schauder

open Filter
open scoped BigOperators InnerProductSpace Topology

set_option maxHeartbeats 1000000 in
/-- The projected sphere trace for a homogeneous ambient field with symmetric derivative. -/
theorem hm_projected_homogeneous_gradient_trace
    (j : ℕ) (G : Vec 3 → Vec 3) (hG : ContDiff ℝ 2 G)
    (hhom : ∀ (t : ℝ), 0 < t → ∀ x : Vec 3, G (t • x) = t ^ j • G x)
    (hsymm : ∀ x v w : Vec 3,
      ⟪fderiv ℝ G x v, w⟫_ℝ = ⟪v, fderiv ℝ G x w⟫_ℝ)
    (θ : hmSphere) :
    let W := fun x : Vec 3 => G x - ⟪G x, x⟫_ℝ • x
    let e := fun a : Fin 3 => (EuclideanSpace.single a 1 : Vec 3)
    let v := fun a : Fin 3 => hmTangentProjection θ (e a)
    hmTangentProjection θ
        ((∑ a : Fin 3, fderiv ℝ (fun x => fderiv ℝ W x (v a)) θ.val (v a)) -
          (2 : ℝ) • fderiv ℝ W θ.val θ.val) + W θ.val =
      hmTangentProjection θ
        (∑ a : Fin 3, fderiv ℝ (fun x => fderiv ℝ G x (e a)) θ.val (e a)) -
        (((j : ℝ) + 1) * ((j : ℝ) + 2) - 1) • W θ.val := by
  intro W e v
  let x : Vec 3 := θ.val
  let S : Vec 3 → ℝ := fun y => ⟪G y, y⟫_ℝ
  let D₂G (a b : Vec 3) := fderiv ℝ (fun y => fderiv ℝ G y b) x a
  let D₂W (a b : Vec 3) := fderiv ℝ (fun y => fderiv ℝ W y b) x a
  have hGd : Differentiable ℝ G := hG.differentiable (by decide)
  have hS : ContDiff ℝ 2 S := by
    change ContDiff ℝ 2 (fun y : Vec 3 => ⟪G y, y⟫_ℝ)
    first
    | exact hG.inner contDiff_id
    | exact hG.inner ℝ contDiff_id
    | fun_prop
  have hSd : Differentiable ℝ S := hS.differentiable (by decide)
  have hW : ContDiff ℝ 2 W := by
    change ContDiff ℝ 2 (fun y => G y - S y • y)
    exact hG.sub (hS.smul contDiff_id)
  have hWd : Differentiable ℝ W := hW.differentiable (by decide)
  have hDiffFDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : Vec 3 → F} (hf : ContDiff ℝ 2 f) :
      Differentiable ℝ (fderiv ℝ f) := by
    have hs : ContDiff ℝ 1 (fderiv ℝ f) := by
      first
      | exact hf.fderiv_right (by decide)
      | fun_prop (disch := decide)
    exact hs.differentiable (by decide)
  have hEval {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : Vec 3 → F} (hf : ContDiff ℝ 2 f) (y b : Vec 3) :
      HasFDerivAt (fun z => fderiv ℝ f z b)
        ((ContinuousLinearMap.apply ℝ F b).comp (fderiv ℝ (fderiv ℝ f) y)) y :=
    (ContinuousLinearMap.apply ℝ F b).hasFDerivAt.comp y
      ((hDiffFDeriv hf y).hasFDerivAt)
  have hRay (u : Vec 3) (t : ℝ) : HasDerivAt (fun s : ℝ => s • u) u t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const u
  have hLine (y u : Vec 3) (t : ℝ) :
      HasDerivAt (fun s : ℝ => y + s • u) u t :=
    (hRay u t).const_add y
  have hDir {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : Vec 3 → F} {y : Vec 3} (hf : DifferentiableAt ℝ f y) (u : Vec 3) :
      HasDerivAt (fun t : ℝ => f (y + t • u)) (fderiv ℝ f y u) 0 := by
    have h : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • u) := by
      simpa only [zero_smul, add_zero] using hf.hasFDerivAt
    exact h.comp_hasDerivAt 0 (hLine y u 0)

  -- On the positive ray the first derivative agrees locally with the power rule.
  have hRayFirst (t : ℝ) (ht : 0 < t) :
      fderiv ℝ G (t • x) x = ((j : ℝ) * t ^ (j - 1)) • G x := by
    have h := (hasDerivAt_pow j t).smul_const (G x)
    have heq : (fun s : ℝ => G (s • x)) =ᶠ[𝓝 t] (fun s => s ^ j • G x) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      exact hhom s hs x
    exact ((hGd (t • x)).hasFDerivAt.comp_hasDerivAt t (hRay x t)).unique
      (h.congr_of_eventuallyEq heq)
  have hEuler : fderiv ℝ G x x = (j : ℝ) • G x := by
    simpa only [one_smul, one_pow, mul_one] using hRayFirst 1 zero_lt_one
  have hRadial : D₂G x x = ((j : ℝ) * ((j : ℝ) - 1)) • G x := by
    have heq : (fun t : ℝ => fderiv ℝ G (t • x) x) =ᶠ[𝓝 (1 : ℝ)]
        (fun t => ((j : ℝ) * t ^ (j - 1)) • G x) := by
      filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact hRayFirst t ht
    have hd : HasDerivAt (fun t : ℝ => fderiv ℝ G (t • x) x) (D₂G x x) 1 := by
      have h : HasFDerivAt (fun y => fderiv ℝ G y x)
          (fderiv ℝ (fun y => fderiv ℝ G y x) x) ((1 : ℝ) • x) := by
        rw [one_smul]
        exact (hEval hG x x).differentiableAt.hasFDerivAt
      exact h.comp_hasDerivAt 1 (hRay x 1)
    have hp := (((hasDerivAt_pow (j - 1) (1 : ℝ)).const_mul (j : ℝ)).smul_const
      (G x)).congr_of_eventuallyEq heq
    have hc : (j : ℝ) * ((j - 1 : ℕ) : ℝ) = (j : ℝ) * ((j : ℝ) - 1) := by
      cases j with
      | zero => simp
      | succ k => simp [Nat.cast_succ]
    simpa only [one_pow, mul_one, hc] using hd.unique hp

  have hDS (u : Vec 3) : fderiv ℝ S x u = ((j : ℝ) + 1) * ⟪G x, u⟫_ℝ := by
    have hGu := hDir (f := G) (y := x) (hGd x) u
    have hu := hLine x u 0
    have hInner : HasDerivAt (fun t : ℝ => S (x + t • u))
        (⟪fderiv ℝ G x u, x⟫_ℝ + ⟪G x, u⟫_ℝ) 0 := by
      simpa only [S, zero_smul, add_zero, add_comm] using hGu.inner ℝ hu
    rw [(hDir (f := S) (y := x) (hSd x) u).unique hInner,
      hsymm x u x, hEuler, real_inner_smul_right]
    rw [real_inner_comm u (G x), add_mul, one_mul]

  -- Differentiate the product S(y) • y before projecting away radial terms.
  have hWFirst (y u : Vec 3) :
      fderiv ℝ W y u = fderiv ℝ G y u - (fderiv ℝ S y u • y + S y • u) := by
    have h := (hDir (f := G) (y := y) (hGd y) u).sub
      ((hDir (f := S) (y := y) (hSd y) u).smul (hLine y u 0))
    simpa only [zero_smul, add_zero, add_comm] using
      (hDir (f := W) (y := y) (hWd y) u).unique h
  have hWSecond (u : Vec 3) :
      D₂W u u = D₂G u u -
        ((fderiv ℝ (fun y => fderiv ℝ S y u) x u • x + fderiv ℝ S x u • u) +
          fderiv ℝ S x u • u) := by
    have hG₂ := hDir (f := fun y => fderiv ℝ G y u) (y := x)
      (hEval hG x u).differentiableAt u
    have hS₂ := hDir (f := fun y => fderiv ℝ S y u) (y := x)
      (hEval hS x u).differentiableAt u
    have hS₁ := hDir (f := S) (y := x) (hSd x) u
    have h := hG₂.sub ((hS₂.smul (hLine x u 0)).add (hS₁.smul_const u))
    have heq : (fun t : ℝ => fderiv ℝ W (x + t • u) u) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => fderiv ℝ G (x + t • u) u -
          (fderiv ℝ S (x + t • u) u • (x + t • u) + S (x + t • u) • u)) :=
      Filter.Eventually.of_forall (fun t => hWFirst (x + t • u) u)
    have hW₂ := hDir (f := fun y => fderiv ℝ W y u) (y := x)
      (hEval hW x u).differentiableAt u
    simpa only [D₂W, D₂G, zero_smul, add_zero, add_comm] using
      hW₂.unique (h.congr_of_eventuallyEq heq)

  let P : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := hmTangentProjection θ
      map_add' := by
        intro a b
        simp only [hmTangentProjection, inner_add_left, add_smul]
        abel
      map_smul' := by
        intro r a
        change hmTangentProjection θ (r • a) = r • hmTangentProjection θ a
        simp only [hmTangentProjection, real_inner_smul_left, smul_sub, smul_smul] }
  have hxnorm : ‖x‖ = 1 := by
    have hx : x ∈ Metric.sphere (0 : Vec 3) 1 := θ.property
    simpa only [dist_zero_right] using Metric.mem_sphere.mp hx
  have hxunit : ⟪x, x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hxnorm, one_pow]
  have hPx : P x = 0 := by
    change x - ⟪x, x⟫_ℝ • x = 0
    rw [hxunit, one_smul, sub_self]
  have hPv (a : Fin 3) : P (v a) = v a := by
    have ht : ⟪v a, x⟫_ℝ = 0 := by
      change ⟪e a - ⟪e a, x⟫_ℝ • x, x⟫_ℝ = 0
      simp only [inner_sub_left, real_inner_smul_left, hxunit, mul_one, sub_self]
    change v a - ⟪v a, x⟫_ℝ • x = v a
    rw [ht, zero_smul, sub_zero]
  have hPG : P (G x) = W x := rfl
  have hWFirstP : P (fderiv ℝ W x x) = (j : ℝ) • W x := by
    rw [hWFirst, hEuler]
    simp only [map_sub, map_add, map_smul, hPx, smul_zero, add_zero, sub_zero, hPG]
  have hWSecondP (a : Fin 3) :
      P (D₂W (v a) (v a)) = P (D₂G (v a) (v a)) -
        (2 * fderiv ℝ S x (v a)) • v a := by
    rw [hWSecond (v a)]
    simp only [map_sub, map_add, map_smul, hPx, hPv, smul_zero, zero_add]
    rw [← add_smul, two_mul]

  -- Apply the scalar trace split to every pairing of the vector Hessian.
  let H := fderiv ℝ (fderiv ℝ G) x
  have hH (a b : Vec 3) : D₂G a b = H a b :=
    congrArg (fun L : Vec 3 →L[ℝ] Vec 3 => L a) (hEval hG x b).fderiv
  let J := ∑ a : Fin 3, D₂G (v a) (v a)
  let T := ∑ a : Fin 3, D₂G (e a) (e a)
  have hTrace : J + D₂G x x = T := by
    have hPair (z : Vec 3) : ⟪J + D₂G x x, z⟫_ℝ = ⟪T, z⟫_ℝ := by
      let B : Vec 3 →ₗ[ℝ] Vec 3 →ₗ[ℝ] ℝ :=
        { toFun := fun a =>
            { toFun := fun b => ⟪H a b, z⟫_ℝ
              map_add' := by intros; simp only [map_add, inner_add_left]
              map_smul' := by
                intro r b
                change ⟪H a (r • b), z⟫_ℝ = r * ⟪H a b, z⟫_ℝ
                rw [map_smul, real_inner_smul_left] }
          map_add' := by
            intro a b
            ext u
            change ⟪H (a + b) u, z⟫_ℝ = ⟪H a u, z⟫_ℝ + ⟪H b u, z⟫_ℝ
            simp only [map_add, ContinuousLinearMap.add_apply, inner_add_left]
          map_smul' := by
            intro r a
            ext u
            change ⟪H (r • a) u, z⟫_ℝ = r * ⟪H a u, z⟫_ℝ
            simp only [map_smul, ContinuousLinearMap.smul_apply, real_inner_smul_left] }
      have ht := hm_sum_bilinear_tangentProjection_add_radial θ B
      change (∑ a : Fin 3, ⟪H (v a) (v a), z⟫_ℝ) + ⟪H x x, z⟫_ℝ =
        ∑ a : Fin 3, ⟪H (e a) (e a), z⟫_ℝ at ht
      simpa only [J, T, inner_add_left, sum_inner, hH] using ht
    let z := J + D₂G x x - T
    have hz : ⟪z, z⟫_ℝ = 0 := by
      change ⟪J + D₂G x x - T, z⟫_ℝ = 0
      rw [inner_sub_left, hPair z, sub_self]
    rw [real_inner_self_eq_norm_sq] at hz
    have hz₀ : z = 0 := by
      by_contra hn
      exact (ne_of_gt (pow_pos (norm_pos_iff.mpr hn) 2)) hz
    exact sub_eq_zero.mp hz₀
  have hTraceP : P J = P T - ((j : ℝ) * ((j : ℝ) - 1)) • W x := by
    have ht := congrArg (fun u => P u) hTrace
    rw [map_add, hRadial, map_smul, hPG] at ht
    exact eq_sub_of_add_eq ht

  -- The projected ambient frame reconstructs the remaining product-rule term.
  have hDSsum : (∑ a : Fin 3, (2 * fderiv ℝ S x (v a)) • v a) =
      (2 * ((j : ℝ) + 1)) • W x := by
    calc
      _ = ∑ a : Fin 3, (2 * ((j : ℝ) + 1)) • (⟪v a, G x⟫_ℝ • v a) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [hDS, real_inner_comm (G x) (v a), smul_smul, mul_assoc]
      _ = _ := by
        rw [← Finset.smul_sum]
        exact congrArg (fun u : Vec 3 => (2 * ((j : ℝ) + 1)) • u)
          (sum_inner_hmTangentProjection_single_smul θ (G x))
  have hSumW : P (∑ a : Fin 3, D₂W (v a) (v a)) =
      P J - (2 * ((j : ℝ) + 1)) • W x := by
    dsimp only [J]
    simp only [map_sum, hWSecondP, Finset.sum_sub_distrib, hDSsum]

  change P ((∑ a : Fin 3, D₂W (v a) (v a)) - (2 : ℝ) • fderiv ℝ W x x) + W x =
    P T - (((j : ℝ) + 1) * ((j : ℝ) + 2) - 1) • W x
  rw [map_sub, map_smul, hSumW, hWFirstP, hTraceP, smul_smul]
  have hCoeff : (j : ℝ) * ((j : ℝ) - 1) + 2 * ((j : ℝ) + 1) + 2 * (j : ℝ) - 1 =
      ((j : ℝ) + 1) * ((j : ℝ) + 2) - 1 := by ring
  calc
    _ = P T - (((j : ℝ) * ((j : ℝ) - 1)) • W x +
          (2 * ((j : ℝ) + 1)) • W x + (2 * (j : ℝ)) • W x - (1 : ℝ) • W x) := by
      rw [one_smul]
      abel
    _ = _ := by rw [← add_smul, ← add_smul, ← sub_smul, hCoeff]

end Schauder
