import Schauder.Geometry.Sphere.LowModes.HmWeightedTraceRotation

namespace Schauder

open Filter
open scoped BigOperators InnerProductSpace Topology

private noncomputable def hmShiftedRotationLinear (θ : hmSphere) : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun v := hmRotationMode v θ
  map_add' v w := by
    ext j
    fin_cases j <;> simp [hmRotationMode, PiLp.add_apply] <;> ring
  map_smul' c v := by
    ext j
    fin_cases j <;> simp [hmRotationMode, PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem hmShiftedRotation_sq (θ : hmSphere) (v : Vec 3)
    (hv : ⟪v, θ.val⟫_ℝ = 0) :
    hmRotationMode (hmRotationMode v θ) θ = -v := by
  have hcoords (a b : Vec 3) :
      ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    first
    | rw [PiLp.inner_apply]
      simp [Fin.sum_univ_three, mul_comm] <;> ring
    | simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three, mul_comm] <;> ring
  have hn : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property
  have hunit : ⟪θ.val, θ.val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [hcoords] at hv hunit
  ext j
  fin_cases j <;> simp [hmRotationMode, PiLp.neg_apply]
  · linear_combination θ.val 0 * hv - v 0 * hunit
  · linear_combination θ.val 1 * hv - v 1 * hunit
  · linear_combination θ.val 2 * hv - v 2 * hunit

private theorem hmShiftedRotation_differentiableAt
    (x : Vec 2 → hmSphere) (v : Vec 2 → Vec 3) (p : Vec 2)
    (hx : DifferentiableAt ℝ (fun q => (x q).val) p)
    (hv : DifferentiableAt ℝ v p) :
    DifferentiableAt ℝ (fun q => hmRotationMode (v q) (x q)) p := by
  let c (j : Fin 3) (q : Vec 2) := hmRotationMode (v q) (x q) j
  have hdv (j : Fin 3) : DifferentiableAt ℝ (fun q => v q j) p := by
    let proj : Vec 3 →L[ℝ] ℝ := EuclideanSpace.proj j
    change DifferentiableAt ℝ (⇑proj ∘ v) p
    exact proj.differentiableAt.comp p hv
  have hdx (j : Fin 3) : DifferentiableAt ℝ (fun q => (x q).val j) p := by
    let proj : Vec 3 →L[ℝ] ℝ := EuclideanSpace.proj j
    change DifferentiableAt ℝ (⇑proj ∘ (fun q => (x q).val)) p
    exact proj.differentiableAt.comp p hx
  have hc (j : Fin 3) : DifferentiableAt ℝ (c j) p := by
    fin_cases j
    · exact ((hdv 1).mul (hdx 2)).sub ((hdv 2).mul (hdx 1))
    · exact ((hdv 2).mul (hdx 0)).sub ((hdv 0).mul (hdx 2))
    · exact ((hdv 0).mul (hdx 1)).sub ((hdv 1).mul (hdx 0))
  have hb (j : Fin 3) : DifferentiableAt ℝ
      (fun _ : Vec 2 => EuclideanSpace.single j (1 : ℝ)) p :=
    differentiableAt_const _
  have heq : (fun q => hmRotationMode (v q) (x q)) = (fun q =>
      c 0 q • EuclideanSpace.single 0 1 + c 1 q • EuclideanSpace.single 1 1 +
        c 2 q • EuclideanSpace.single 2 1) := by
    funext q
    ext j
    change c j q = _
    fin_cases j <;>
      simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
  rw [heq]
  exact (((hc 0).smul (hb 0)).add ((hc 1).smul (hb 1))).add ((hc 2).smul (hb 2))

/-- The first-jet identity also holds where the field is not differentiable:
its rotation cannot be differentiable there, since rotating twice gives `-v`. -/
private theorem hmShiftedRotation_jetOne
    (x : Vec 2 → hmSphere) (v : hmSphere → Vec 3) (p : Vec 2)
    (hx : DifferentiableAt ℝ (fun q => (x q).val) p)
    (htan : ∀ θ : hmSphere, ⟪v θ, θ.val⟫_ℝ = 0) (J : Fin 1 → Fin 2) :
    hmChartJet x (fun θ => hmRotationMode (v θ) θ) 1 p J =
      hmRotationMode (hmChartJet x v 1 p J) (x p) := by
  by_cases hv : DifferentiableAt ℝ (fun q => v (x q)) p
  · exact hmChartJet_one_rotate_tangent x v p hx hv htan J
  · have hr : ¬ DifferentiableAt ℝ (fun q => hmRotationMode (v (x q)) (x q)) p := by
      intro hd
      have h := (hmShiftedRotation_differentiableAt x _ p hx hd).neg
      have heq :
          -(fun q => hmRotationMode (hmRotationMode (v (x q)) (x q)) (x q)) =
            (fun q => v (x q)) := by
        funext q
        change -hmRotationMode (hmRotationMode (v (x q)) (x q)) (x q) = v (x q)
        rw [hmShiftedRotation_sq (x q) (v (x q)) (htan (x q)), neg_neg]
      rw [heq] at h
      exact hv h
    have hproj : hmTangentProjection (x p) 0 = 0 := by
      simp [hmTangentProjection]
    simp only [hmChartJet, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      chartPartial, fderiv_zero_of_not_differentiableAt hv,
      fderiv_zero_of_not_differentiableAt hr, ContinuousLinearMap.zero_apply, hproj]
    exact ((hmShiftedRotationLinear (x p)).map_zero).symm

private theorem hmShiftedRotation_projection_inner (θ : hmSphere) (v : Vec 3) :
    ⟪hmTangentProjection θ v, θ.val⟫_ℝ = 0 := by
  have hn : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property
  have hθ : ⟪θ.val, θ.val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  simp only [hmTangentProjection, inner_sub_left, real_inner_smul_left,
    hθ, mul_one, sub_self]

private theorem hmShiftedRotation_jetTwo
    (P : LinkAtlas 2 hmSphere) (i : Fin P.count) (u : hmSphere → Vec 3)
    (hu : ∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0)
    {p : Vec 2} (hp : p ∈ (P.param i).source) (I : Fin 2 → Fin 2) :
    hmChartJet (P.param i) (fun θ => hmRotationMode (u θ) θ) 2 p I =
      hmRotationMode (hmChartJet (P.param i) u 2 p I) ((P.param i) p) := by
  let x := P.param i
  let r : hmSphere → Vec 3 := fun θ => hmRotationMode (u θ) θ
  let k := I 0
  let J : Fin 1 → Fin 2 := fun a => I a.succ
  let R := hmShiftedRotationLinear (x p)
  have hopen : IsOpen x.source := by
    first
    | exact x.open_source
    | dsimp only [x]
      cases P
      solve_by_elim
  have hx₁ : ContDiffOn ℝ 1 (fun q => (x q).val) x.source := by
    dsimp only [x]
    cases P
    first
    | solve_by_elim
    | refine ContDiffOn.of_le ?_ ?_
      · solve_by_elim
      · first | exact le_top | norm_num
    | apply ContDiff.contDiffOn
      solve_by_elim
  have hxd (q : Vec 2) (hq : q ∈ x.source) :
      DifferentiableAt ℝ (fun z => (x z).val) q :=
    (hx₁.differentiableOn (by norm_num) q hq).differentiableAt (hopen.mem_nhds hq)
  have hfirst (q : Vec 2) (hq : q ∈ x.source) (K : Fin 1 → Fin 2) :
      hmChartJet x r 1 q K = hmRotationMode (hmChartJet x u 1 q K) (x q) :=
    hmShiftedRotation_jetOne x u q (hxd q hq) hu K
  have hjetTan (q : Vec 2) : ⟪hmChartJet x u 1 q J, (x q).val⟫_ℝ = 0 := by
    simpa only [hmChartJet, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using
      hmShiftedRotation_projection_inner (x q)
        (chartPartial (J 0) (fun z => u (x z)) q)

  let w (θ : hmSphere) := hmTangentProjection θ (hmChartJet x u 1 (x.symm θ) J)
  have hw (q : Vec 2) (hq : q ∈ x.source) : w (x q) = hmChartJet x u 1 q J := by
    have hinv : x.symm (x q) = q := by
      first
      | exact x.left_inv hq
      | exact x.left_inv q hq
      | exact x.toPartialEquiv.left_inv hq
    dsimp only [w]
    rw [hinv]
    simp only [hmTangentProjection, hjetTan q, zero_smul, sub_zero]
  have hwLocal : (fun q => w (x q)) =ᶠ[𝓝 p] (fun q => hmChartJet x u 1 q J) := by
    filter_upwards [hopen.mem_nhds hp] with q hq using hw q hq
  have hrLocal : (fun q => hmRotationMode (w (x q)) (x q)) =ᶠ[𝓝 p]
      (fun q => hmChartJet x r 1 q J) := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact (congrArg (fun v => hmRotationMode v (x q)) (hw q hq)).trans
      (hfirst q hq J).symm
  have hwPartial : chartPartial k (fun q => w (x q)) p =
      chartPartial k (fun q => hmChartJet x u 1 q J) p :=
    congrArg (fun L : Vec 2 →L[ℝ] Vec 3 => L (EuclideanSpace.single k 1)) hwLocal.fderiv_eq
  have hrPartial : chartPartial k (fun q => hmRotationMode (w (x q)) (x q)) p =
      chartPartial k (fun q => hmChartJet x r 1 q J) p :=
    congrArg (fun L : Vec 2 →L[ℝ] Vec 3 => L (EuclideanSpace.single k 1)) hrLocal.fderiv_eq
  have hprincipal :
      hmTangentProjection (x p) (chartPartial k (fun q => hmChartJet x r 1 q J) p) =
        R (hmTangentProjection (x p) (chartPartial k (fun q => hmChartJet x u 1 q J) p)) := by
    have h := hmShiftedRotation_jetOne x w p (hxd p hp)
      (fun θ => hmShiftedRotation_projection_inner θ _) (fun _ => k)
    simp only [hmChartJet, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h
    rw [hrPartial, hwPartial] at h
    exact h

  change
    hmTangentProjection (x p) (chartPartial k (fun q => hmChartJet x r 1 q J) p) -
        (∑ a : Fin 1, ∑ b : Fin 2,
          linkChristoffel x p k (J a) b • hmChartJet x r 1 p (Function.update J a b)) =
      R (hmTangentProjection (x p) (chartPartial k (fun q => hmChartJet x u 1 q J) p) -
        (∑ a : Fin 1, ∑ b : Fin 2,
          linkChristoffel x p k (J a) b • hmChartJet x u 1 p (Function.update J a b)))
  rw [hprincipal, map_sub]
  simp only [map_sum, map_smul]
  refine congrArg (fun v : Vec 3 => _ - v) (Finset.sum_congr rfl fun a _ => ?_)
  refine Finset.sum_congr rfl fun b _ => ?_
  exact congrArg (fun v : Vec 3 => linkChristoffel x p k (J a) b • v)
    (hfirst p hp (Function.update J a b))

/-- Tangent rotation commutes with the chart expression for the positive shifted operator. -/
theorem LinkAtlas.hmShiftedWeightedTrace_rotate
    (P : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (hu : ∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0)
    (i : Fin P.count) (p : Vec 2) (hp : p ∈ P.integrationCell i) :
    let θ : hmSphere := P.param i p
    let rotate := fun v : hmSphere → Vec 3 => fun x : hmSphere => hmRotationMode (v x) x
    let shifted := fun v : hmSphere → Vec 3 =>
      -(∑ a : Fin 3,
        hmWeightedJet P (s := 2) v ⟨⟨2, by decide⟩, (i, fun _ => a)⟩ p) -
        hmWeightedJet P (s := 2) v ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ p
    shifted (rotate u) = hmRotationMode (shifted u) θ := by
  let R := hmShiftedRotationLinear (P.param i p)
  let r : hmSphere → Vec 3 := fun θ => hmRotationMode (u θ) θ
  let S (v : hmSphere → Vec 3) := ∑ a : Fin 3,
    hmWeightedJet P (s := 2) v ⟨⟨2, by decide⟩, (i, fun _ => a)⟩ p
  let Z (v : hmSphere → Vec 3) :=
    hmWeightedJet P (s := 2) v ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ p
  change -S r - Z r = R (-S u - Z u)
  have hS : S r = R (S u) := by
    by_cases hsmooth : ∀ (j : Fin P.count) (a : ℕ),
        ContDiffOn ℝ a (fun q => u ((P.param j) q)) (P.param j).source
    · -- The checked trace uses the same `v × θ` convention as `R`.
      exact P.sum_hmWeightedJet_two_rotate_tangent u hu hsmooth i p hp
    · dsimp only [S]
      rw [P.sum_hmWeightedJet_two (s := 2) (le_refl 2) r hp,
        P.sum_hmWeightedJet_two (s := 2) (le_refl 2) u hp, map_smul, map_sum]
      simp only [map_smul]
      apply congrArg (fun v : Vec 3 =>
        Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) • v)
      refine Finset.sum_congr rfl fun I _ => ?_
      exact congrArg
        (fun v : Vec 3 => (linkChartMetric (P.param i) p)⁻¹ (I 0) (I 1) • v)
        (hmShiftedRotation_jetTwo P i u hu hp.1 I)
  have hZ : Z r = R (Z u) := by
    -- The empty frame product is one, leaving only the common chart weight.
    simp only [Z, hmWeightedJet, Set.indicator_of_mem hp, Finset.univ_eq_empty,
      Finset.prod_empty, one_smul, hmChartJet, map_smul, map_sum] <;> rfl
  rw [hS, hZ, map_sub, map_neg]

end Schauder
