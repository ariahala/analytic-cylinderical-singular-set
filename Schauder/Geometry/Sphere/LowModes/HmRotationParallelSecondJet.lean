import Schauder.Geometry.Sphere.LowModes.HmRotationParallelFirstJet

namespace Schauder

open Filter
open scoped BigOperators InnerProductSpace Topology

private theorem hmSecondJet_projection_tangent (θ : hmSphere) (v : Vec 3) :
    ⟪hmTangentProjection θ v, θ.val⟫_ℝ = 0 := by
  have hn : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property
  have hθ : ⟪θ.val, θ.val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  simp only [hmTangentProjection, inner_sub_left, real_inner_smul_left,
    hθ, mul_one, sub_self]

private theorem hmSecondJet_projection_eq_self (θ : hmSphere) (v : Vec 3)
    (hv : ⟪v, θ.val⟫_ℝ = 0) : hmTangentProjection θ v = v := by
  simp only [hmTangentProjection, hv, zero_smul, sub_zero]

private noncomputable def hmSecondJet_rotationLinear (θ : hmSphere) : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun v := hmRotationMode v θ
  map_add' v w := by
    ext j
    fin_cases j <;> simp [hmRotationMode, PiLp.add_apply] <;> ring
  map_smul' c v := by
    ext j
    fin_cases j <;> simp [hmRotationMode, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem hmChartJet_two_rotate_tangent
    (P : LinkAtlas 2 hmSphere) (i : Fin P.count) (u : hmSphere → Vec 3)
    (htan : ∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ a : ℕ,
      ContDiffOn ℝ a (fun q => u ((P.param i) q)) (P.param i).source)
    {p : Vec 2} (hp : p ∈ (P.param i).source) (I : Fin 2 → Fin 2) :
    hmChartJet (P.param i) (fun θ => hmRotationMode (u θ) θ) 2 p I =
      hmRotationMode (hmChartJet (P.param i) u 2 p I) ((P.param i) p) := by
  let x := P.param i
  let r : hmSphere → Vec 3 := fun θ => hmRotationMode (u θ) θ
  let k := I 0
  let J : Fin 1 → Fin 2 := fun a => I a.succ
  let R := hmSecondJet_rotationLinear (x p)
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
  have hud (q : Vec 2) (hq : q ∈ x.source) :
      DifferentiableAt ℝ (fun z => u (x z)) q :=
    ((hsmooth 1).differentiableOn (by norm_num) q hq).differentiableAt
      (hopen.mem_nhds hq)
  have hfirst (q : Vec 2) (hq : q ∈ x.source) (K : Fin 1 → Fin 2) :
      hmChartJet x r 1 q K = hmRotationMode (hmChartJet x u 1 q K) (x q) :=
    hmChartJet_one_rotate_tangent x u q (hxd q hq) (hud q hq) htan K

  have hwithin : ContDiffOn ℝ 1
      (fderivWithin ℝ (fun q => u (x q)) x.source) x.source := by
    apply (hsmooth 2).fderivWithin <;> first | exact hopen.uniqueDiffOn | norm_num
  have hpartialSmooth : ContDiffOn ℝ 1
      (fun q => chartPartial (J 0) (fun z => u (x z)) q) x.source := by
    have heval : ContDiffOn ℝ 1
        (fun q => fderivWithin ℝ (fun z => u (x z)) x.source q
          (EuclideanSpace.single (J 0) 1)) x.source := by
      first
      | exact hwithin.clm_apply contDiffOn_const
      | fun_prop
    refine heval.congr fun q hq => ?_
    change fderiv ℝ (fun z => u (x z)) q (EuclideanSpace.single (J 0) 1) = _
    rw [fderivWithin_eq_fderiv (hopen.uniqueDiffOn q hq) (hud q hq)]
  have hjetSmooth : ContDiffOn ℝ 1 (fun q => hmChartJet x u 1 q J) x.source := by
    have hinner : ContDiffOn ℝ 1
        (fun q => ⟪chartPartial (J 0) (fun z => u (x z)) q, (x q).val⟫_ℝ)
        x.source := by
      first
      | exact hpartialSmooth.inner ℝ hx₁
      | exact hpartialSmooth.inner hx₁
      | fun_prop
    simp only [hmChartJet, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      hmTangentProjection]
    exact (hpartialSmooth.sub (hinner.smul hx₁)).congr (fun _ _ => rfl)
  have hjetTan (q : Vec 2) : ⟪hmChartJet x u 1 q J, (x q).val⟫_ℝ = 0 := by
    simpa only [hmChartJet, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using
      hmSecondJet_projection_tangent (x q) (chartPartial (J 0) (fun z => u (x z)) q)

  let w (θ : hmSphere) := hmTangentProjection θ (hmChartJet x u 1 (x.symm θ) J)
  have hw (q : Vec 2) (hq : q ∈ x.source) : w (x q) = hmChartJet x u 1 q J := by
    have hinv : x.symm (x q) = q := by
      first
      | exact x.left_inv hq
      | exact x.left_inv q hq
      | exact x.toPartialEquiv.left_inv hq
    dsimp only [w]
    rw [hinv]
    exact hmSecondJet_projection_eq_self (x q) _ (hjetTan q)
  have hwSmooth : ContDiffOn ℝ 1 (fun q => w (x q)) x.source :=
    hjetSmooth.congr fun q hq => hw q hq
  have hwd : DifferentiableAt ℝ (fun q => w (x q)) p :=
    (hwSmooth.differentiableOn (by norm_num) p hp).differentiableAt (hopen.mem_nhds hp)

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
    have h := hmChartJet_one_rotate_tangent x w p (hxd p hp) hwd
      (fun θ => hmSecondJet_projection_tangent θ _) (fun _ => k)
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

end Schauder
