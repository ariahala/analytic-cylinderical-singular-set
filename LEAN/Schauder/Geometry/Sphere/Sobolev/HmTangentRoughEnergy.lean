import Schauder.Geometry.Sphere.Sobolev.HmIntrinsicSobolevNorm
import Schauder.Geometry.Sphere.Jets.HmSecondJetMetricProduct
import Schauder.Geometry.Link.Jacobi.LinkScalarGreen
import Schauder.Geometry.Sphere.Jacobi.HmCompletedShiftedTraceSymmetry

/-! The order-one tangent Sobolev norm from the rough Laplacian energy. -/

namespace Schauder

open Filter MeasureTheory Bundle
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology

open private sum_sq_hmTangentFrameJet_eq_integral
  from Schauder.Geometry.Sphere.Sobolev.HmIntrinsicSobolevNorm
open private integral_compactJet_cells from Schauder.Geometry.Link.Sobolev.LinkFullCompactChartCoordinateJetL2
open private hmValueChartEquiv hm_value_inner_eq_sum
  from Schauder.Geometry.Sphere.Jacobi.HmCompletedShiftedTraceSymmetry

noncomputable section

theorem LinkAtlas.hm_squared_value_chart_trace_eq_frame_energy
    (A : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3) (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
      (fun p => u ((A.param i) p)) (A.param i).source)
    (i : Fin A.count) (p : Vec 2) (hp : p ∈ (A.param i).source) :
    let x : Vec 2 → hmSphere := A.param i
    let g : Vec 2 → ℝ := fun q => ‖u (x q)‖ ^ 2
    let D : Fin 2 → (Vec 2 → ℝ) → Vec 2 → ℝ := fun a f q =>
      fderiv ℝ f q (EuclideanSpace.single a 1)
    (∑ a : Fin 2, ∑ b : Fin 2, (linkChartMetric x p)⁻¹ a b *
      (D a (D b g) p - ∑ c : Fin 2, linkChristoffel x p a b c * D c g p)) =
      2 * ((∑ e : Fin 3, ‖hmTangentFrameJet x u 1 (fun _ => e) p‖ ^ 2) +
        ⟪u (x p), ∑ e : Fin 3, hmTangentFrameJet x u 2 (fun _ => e) p⟫_ℝ) := by
  intro x g D
  let U : Vec 3 := u (x p)
  let C (a : Fin 2) (e : Fin 3) := projectedChartCoeff x p a e
  let M (a b : Fin 2) := (linkChartMetric x p)⁻¹ a b
  let T (a : Fin 2) := hmChartJet x u 1 p (fun _ => a)
  let H (a b : Fin 2) := hmChartJet x u 2 p ![a, b]
  have hg : g = (fun q => ⟪u (x q), u (x q)⟫_ℝ) :=
    funext fun q => (real_inner_self_eq_norm_sq (u (x q))).symm
  have hhessian (a b : Fin 2) :
      D a (D b g) p - (∑ c : Fin 2, linkChristoffel x p a b c * D c g p) =
        2 * (⟪U, H a b⟫_ℝ + ⟪T a, T b⟫_ℝ) := by
    rw [hg]
    let J : Fin 2 → Fin 2 := Fin.cons a (fun _ : Fin 1 => b)
    have hJ : J = ![a, b] := by
      funext k
      fin_cases k <;> rfl
    have hU := A.hmChartJet_two_inner_product_rule u u htan htan i (hsmooth i) (hsmooth i) p hp a b
    change _ = ⟪hmChartJet x u 2 p J, U⟫_ℝ + ⟪U, hmChartJet x u 2 p J⟫_ℝ +
      ⟪T a, T b⟫_ℝ + ⟪T b, T a⟫_ℝ at hU
    let g' (q : Vec 2) : ℝ := ⟪u ((A.param i) q), u ((A.param i) q)⟫_ℝ
    change chartPartial a (chartPartial b g') p -
      (∑ c : Fin 2, linkChristoffel (A.param i) p a b c * chartPartial c g' p) =
      2 * (⟪U, H a b⟫_ℝ + ⟪T a, T b⟫_ℝ)
    rw [show g' = _ from rfl, hU, hJ, real_inner_comm U (hmChartJet x u 2 p ![a, b]), real_inner_comm (T a) (T b)]
    change _ = 2 * (⟪U, hmChartJet x u 2 p ![a, b]⟫_ℝ + ⟪T a, T b⟫_ℝ)
    ring
  -- Reindex chart jets by their one or two coordinate slots.
  let E₁ : Fin 2 ≃ (Fin 1 → Fin 2) :=
    { toFun := fun a _ => a
      invFun := fun I => I 0
      left_inv := fun _ => rfl
      right_inv := by
        intro I
        funext k
        fin_cases k
        rfl }
  let E₂ : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun ab => ![ab.1, ab.2]
      invFun := fun I => (I 0, I 1)
      left_inv := by
        rintro ⟨a, b⟩
        rfl
      right_inv := by
        intro I
        funext k
        fin_cases k <;> rfl }
  have hframe₁ (e : Fin 3) :
      hmTangentFrameJet x u 1 (fun _ => e) p = ∑ a : Fin 2, C a e • T a := by
    calc
      _ = ∑ a : Fin 2,
          (∏ k : Fin 1, C (E₁ a k) e) • hmChartJet x u 1 p (E₁ a) :=
        (E₁.sum_comp (fun I => (∏ k : Fin 1, C (I k) e) •
          hmChartJet x u 1 p I)).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        change (∏ _k : Fin 1, C a e) • T a = C a e • T a
        simp only [Fin.prod_univ_one]
  have hframe₂ (e : Fin 3) :
      hmTangentFrameJet x u 2 (fun _ => e) p =
        ∑ a : Fin 2, ∑ b : Fin 2, (C a e * C b e) • H a b := by
    calc
      _ = ∑ ab : Fin 2 × Fin 2,
          (∏ k : Fin 2, C (E₂ ab k) e) • hmChartJet x u 2 p (E₂ ab) :=
        (E₂.sum_comp (fun I => (∏ k : Fin 2, C (I k) e) •
          hmChartJet x u 2 p I)).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        change (∏ k : Fin 2, C ((![a, b] : Fin 2 → Fin 2) k) e) • H a b =
          (C a e * C b e) • H a b
        have ha : (![a, b] : Fin 2 → Fin 2) 0 = a := rfl
        have hb : (![a, b] : Fin 2 → Fin 2) 1 = b := rfl
        simp only [Fin.prod_univ_two, ha, hb]
  have hcontract (K : Fin 2 → Fin 2 → ℝ) :
      (∑ e : Fin 3, ∑ a : Fin 2, ∑ b : Fin 2, (C a e * C b e) * K a b) =
        ∑ a : Fin 2, ∑ b : Fin 2, M a b * K a b := by
    have hcoeff (a b : Fin 2) : ∑ e : Fin 3, C a e * C b e = M a b :=
      A.sum_projectedChartCoeff_mul hp a b
    calc
      _ = ∑ a : Fin 2, ∑ b : Fin 2, ∑ e : Fin 3, (C a e * C b e) * K a b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by simp_rw [← Finset.sum_mul, hcoeff]
  have hgradient :
      (∑ e : Fin 3, ‖hmTangentFrameJet x u 1 (fun _ => e) p‖ ^ 2) =
        ∑ a : Fin 2, ∑ b : Fin 2, M a b * ⟪T a, T b⟫_ℝ := by
    calc
      _ = ∑ e : Fin 3, ∑ a : Fin 2, ∑ b : Fin 2,
          (C a e * C b e) * ⟪T a, T b⟫_ℝ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← real_inner_self_eq_norm_sq, hframe₁ e]
        simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
      _ = _ := hcontract (fun a b => ⟪T a, T b⟫_ℝ)
  have htrace :
      ⟪U, ∑ e : Fin 3, hmTangentFrameJet x u 2 (fun _ => e) p⟫_ℝ =
        ∑ a : Fin 2, ∑ b : Fin 2, M a b * ⟪U, H a b⟫_ℝ := by
    calc
      _ = ∑ e : Fin 3, ∑ a : Fin 2, ∑ b : Fin 2,
          (C a e * C b e) * ⟪U, H a b⟫_ℝ := by
        simp only [hframe₂, inner_sum, real_inner_smul_right]
      _ = _ := hcontract (fun a b => ⟪U, H a b⟫_ℝ)
  change (∑ a : Fin 2, ∑ b : Fin 2, M a b *
      (D a (D b g) p - ∑ c : Fin 2, linkChristoffel x p a b c * D c g p)) =
    2 * ((∑ e : Fin 3, ‖hmTangentFrameJet x u 1 (fun _ => e) p‖ ^ 2) +
      ⟪U, ∑ e : Fin 3, hmTangentFrameJet x u 2 (fun _ => e) p⟫_ℝ)
  rw [hgradient, htrace]
  calc
    _ = ∑ a : Fin 2, ∑ b : Fin 2,
        2 * (M a b * ⟪T a, T b⟫_ℝ + M a b * ⟪U, H a b⟫_ℝ) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hhessian a b]
      ring
    _ = _ := by simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]


set_option maxHeartbeats 700000 in
/-- For a smooth tangent field, the first geometric Sobolev norm is the
quadratic form of one minus the connection Laplacian. -/
theorem LinkAtlas.hmTangentSobolevNormSq_one_eq_rough_energy
    (A : LinkAtlas 2 hmSphere) (u v : hmSphere → Vec 3)
    (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
      (fun p => u ((A.param i) p)) (A.param i).source)
    (hv : ∀ (i : Fin A.count) (p : Vec 2), p ∈ (A.param i).source →
      v ((A.param i) p) = u ((A.param i) p) -
        ∑ a : Fin 3, hmTangentFrameJet (A.param i) u 2 (fun _ => a) p) :
    hmTangentSobolevNormSq A 1 u = ∫ θ, ⟪u θ, v θ⟫_ℝ ∂A.riemannianVolume := by
  let := A.chartedSpace
  let := A.isManifold
  let : CompactSpace hmSphere := isCompact_iff_compactSpace.mp A.compact_link
  let : IsFiniteMeasure A.riemannianVolume := by
    let : Bundle.RiemannianBundle (fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ) :=
      ⟨A.inducedMetric.toRiemannianMetric⟩
    let := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
    let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, Vec 2)) (n := ∞) (F := Vec 2)
      (V := fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ)
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec 2)) hmSphere)
    infer_instance
  have hframe0 (i : Fin A.count) (p : Vec 2) (a : Fin 0 → Fin 3) :
      hmTangentFrameJet (A.param i) u 0 a p = u ((A.param i) p) := by
    simp only [hmTangentFrameJet, hmChartJet, Fin.prod_univ_zero, one_smul, Fintype.sum_unique]
  have hcu : Continuous u := by
    obtain ⟨F, hF, hchart⟩ := A.exists_continuous_hmTangentFrameJet u htan hsmooth 0 Fin.elim0
    have he : F = u := by
      funext θ
      obtain ⟨i, hi⟩ := A.covers θ
      let p := (A.param i).symm θ
      have hp := (A.param i).map_target hi
      have hpθ := (A.param i).right_inv hi
      have h := hchart i p hp
      rw [hframe0, hpθ] at h
      exact h
    exact he ▸ hF
  let f (θ : hmSphere) := ‖u θ‖ ^ 2
  have hf : ContMDiff (𝓘(ℝ, Vec 2)) 𝓘(ℝ) 2 f := by
    intro θ
    let i := (A.covers θ).choose
    let x := A.param i
    let p := x.symm θ
    have hp : p ∈ x.source := x.map_target (A.covers θ).choose_spec
    apply contMDiffAt_iff.mpr
    refine ⟨(hcu.norm.pow 2).continuousAt, ?_⟩
    change ContDiffWithinAt ℝ 2 (fun q : Vec 2 => ‖u (x q)‖ ^ 2) _ p
    have hU := (hsmooth i 2).contDiffAt (x.open_source.mem_nhds hp)
    exact (hU.norm_sq (𝕜 := ℝ)).contDiffWithinAt
  have hone : ContMDiff (𝓘(ℝ, Vec 2)) 𝓘(ℝ) 2 (fun _ : hmSphere => (1 : ℝ)) := contMDiff_const
  have hlap_one (θ : hmSphere) : A.scalarLaplacian (fun _ : hmSphere => (1 : ℝ)) θ = 0 := by
    obtain ⟨i, hi⟩ := A.covers θ
    let p := (A.param i).symm θ
    have hp : p ∈ (A.param i).source := (A.param i).map_target hi
    have hpartial (a : Fin 2) (c : ℝ) : chartPartial a (fun _ : Vec 2 => c) = (fun _ => 0) := by
      funext q
      simp [chartPartial]
    rw [← (A.param i).right_inv hi, A.scalarLaplacian_param hone hp]
    simp only [Function.comp_def, hpartial, mul_zero, Finset.sum_const_zero, sub_zero]
  have hzero : (∫ θ, A.scalarLaplacian f θ ∂A.riemannianVolume) = 0 := by
    simpa only [one_mul, hlap_one, zero_mul, integral_zero] using
      A.integral_mul_scalarLaplacian_eq hone hf
  choose F hF hchart using fun a : Fin 1 → Fin 3 =>
    A.exists_continuous_hmTangentFrameJet u htan hsmooth 1 a
  choose G hG hchartG using fun a : Fin 3 =>
    A.exists_continuous_hmTangentFrameJet u htan hsmooth 2 (fun _ => a)
  let e : Fin 3 ≃ (Fin 1 → Fin 3) :=
    ⟨fun a _ => a, fun a => a 0, fun _ => rfl,
      fun a => funext fun i => congrArg a (Fin.eq_zero i).symm⟩
  let E (θ : hmSphere) := ∑ a, ‖F a θ‖ ^ 2
  let R (θ : hmSphere) := ∑ a, ⟪u θ, G a θ⟫_ℝ
  have hEc : Continuous E := continuous_finsetSum Finset.univ fun a _ => (hF a).norm.pow 2
  have hRc : Continuous R := continuous_finsetSum Finset.univ fun a _ => hcu.inner (hG a)
  have hFi (a : Fin 1 → Fin 3) : Integrable (fun θ => ‖F a θ‖ ^ 2) A.riemannianVolume :=
    ((hF a).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEi : Integrable E A.riemannianVolume :=
    hEc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace E)
  have hRi : Integrable R A.riemannianVolume :=
    hRc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace R)
  have hfi : Integrable f A.riemannianVolume :=
    (hcu.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have htrace (i : Fin A.count) (p : Vec 2) (hp : p ∈ (A.param i).source) :
      A.scalarLaplacian f ((A.param i) p) = 2 * (E ((A.param i) p) + R ((A.param i) p)) := by
    let x := A.param i
    let K (ab : Fin 2 × Fin 2) := (linkChartMetric x p)⁻¹ ab.1 ab.2 *
      (chartPartial ab.1 (chartPartial ab.2 (f ∘ x)) p -
        ∑ c : Fin 2, linkChristoffel x p ab.1 ab.2 c * chartPartial c (f ∘ x) p)
    have he : E (x p) = ∑ a : Fin 3, ‖hmTangentFrameJet x u 1 (fun _ => a) p‖ ^ 2 := by
      change (∑ a, ‖F a (x p)‖ ^ 2) = _
      rw [← e.sum_comp (fun a => ‖F a (x p)‖ ^ 2)]
      exact Finset.sum_congr rfl fun a _ => by rw [hchart (e a) i p hp]; rfl
    have hr : R (x p) = ⟪u (x p), ∑ a : Fin 3, hmTangentFrameJet x u 2 (fun _ => a) p⟫_ℝ := by
      simp only [R, inner_sum]
      exact Finset.sum_congr rfl fun a _ =>
        congrArg (fun w => ⟪u (x p), w⟫_ℝ) (hchartG a i p hp)
    calc
      A.scalarLaplacian f (x p) = ∑ J : Fin 2 → Fin 2, K (J 0, J 1) :=
        A.scalarLaplacian_param hf hp
      _ = ∑ ab : Fin 2 × Fin 2, K ab :=
        (Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)).symm K
          (fun J => K (J 0, J 1)) (fun ⟨a, b⟩ => rfl)).symm
      _ = ∑ a : Fin 2, ∑ b : Fin 2, K (a, b) := Fintype.sum_prod_type K
      _ = _ := by
        rw [he, hr]
        exact A.hm_squared_value_chart_trace_eq_frame_energy u htan hsmooth i p hp
  have hL : A.scalarLaplacian f = fun θ => 2 * (E θ + R θ) := by
    funext θ
    obtain ⟨i, hi⟩ := A.covers θ
    let p := (A.param i).symm θ
    have h := htrace i p ((A.param i).map_target hi)
    rwa [(A.param i).right_inv hi] at h
  have henergy : (∫ θ, E θ ∂A.riemannianVolume) = -(∫ θ, R θ ∂A.riemannianVolume) := by
    rw [hL, integral_const_mul, integral_add hEi hRi] at hzero
    linarith only [hzero]
  have hV θ : v θ = u θ - ∑ a, G a θ := by
    obtain ⟨i, hi⟩ := A.covers θ
    let p := (A.param i).symm θ
    have hp := (A.param i).map_target hi
    have h := hv i p hp
    have hsum : (∑ a, G a ((A.param i) p)) =
        ∑ a : Fin 3, hmTangentFrameJet (A.param i) u 2 (fun _ => a) p :=
      Finset.sum_congr rfl fun a _ => hchartG a i p hp
    rw [← hsum, (A.param i).right_inv hi] at h
    exact h
  have hinner : (fun θ => ⟪u θ, v θ⟫_ℝ) = fun θ => f θ - R θ := by
    funext θ
    simp only [hV θ, inner_sub_right, real_inner_self_eq_norm_sq, inner_sum, f, R]
  rw [hinner, integral_sub hfi hRi, sub_eq_add_neg, ← henergy]
  let J := smoothHmTangentSobolev A u htan hsmooth 1
  have hJ (t : LinkJetIndex A 1) : ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (J.val t) p = hmWeightedJet A u t p := ae_smoothHmTangentSobolev A u htan hsmooth t
  rw [← norm_sq_hmSmoothTangentJet A u J.val hJ, PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  change (∑ j : Fin 2, ∑ i : Fin A.count, ∑ a : Fin j.val → Fin 3,
    ‖J.val ⟨j, i, a⟩‖ ^ 2) = _
  rw [Fin.sum_univ_two]
  congr 1
  · rw [Finset.sum_comm]
    calc
      (∑ a : Fin 0 → Fin 3, ∑ i : Fin A.count, ‖J.val ⟨0, i, a⟩‖ ^ 2) =
          ∑ _a : Fin 0 → Fin 3, ∫ θ, f θ ∂A.riemannianVolume := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact sum_sq_hmTangentFrameJet_eq_integral A u J.val hJ 0 a u hcu
          (fun i p _ => (hframe0 i p a).symm)
      _ = _ := by simp only [Fintype.sum_unique]
  · rw [Finset.sum_comm]
    calc
      (∑ a : Fin 1 → Fin 3, ∑ i : Fin A.count, ‖J.val ⟨1, i, a⟩‖ ^ 2) =
          ∑ a : Fin 1 → Fin 3, ∫ θ, ‖F a θ‖ ^ 2 ∂A.riemannianVolume :=
        Finset.sum_congr rfl fun a _ =>
          sum_sq_hmTangentFrameJet_eq_integral A u J.val hJ 1 a (F a) (hF a) (hchart a)
      _ = _ := (integral_finsetSum Finset.univ fun a _ => hFi a).symm

/-- The order-zero chart pairing is the intrinsic sphere `L²` pairing. -/
theorem inner_hmValueJet_eq_riemannianVolume (A : LinkAtlas 2 hmSphere)
    (u v : hmSphere → Vec 3) (hcu : Continuous u) (hcv : Continuous v)
    (U V : LinkJetL2 A 0)
    (hU : ∀ t : LinkJetIndex A 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (U t) p = hmWeightedJet A u t p)
    (hV : ∀ t : LinkJetIndex A 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (V t) p = hmWeightedJet A v t p) :
    ⟪U, V⟫_ℝ = ∫ θ, ⟪u θ, v θ⟫_ℝ ∂A.riemannianVolume := by
  let f (θ : hmSphere) := ⟪u θ, v θ⟫_ℝ
  let : CompactSpace hmSphere := isCompact_iff_compactSpace.mp A.compact_link
  let := A.chartedSpace
  let := A.isManifold
  let : RiemannianBundle (fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec 2)) (n := ∞) (F := Vec 2)
    (V := fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ)
  let : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec 2)) hmSphere)
    infer_instance
  have hf : Integrable f A.riemannianVolume :=
    (hcu.inner hcv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [hm_value_inner_eq_sum, integral_compactJet_cells A f hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  let t := hmValueChartEquiv A i
  have hS := A.measurableSet_integrationCell i
  change ⟪U t, V t⟫_ℝ = _
  rw [A.setIntegral_riemannianVolume_param_image hS (fun _ hp => hp.1), L2.inner_def]
  have he : (fun p => ⟪(U t) p, (V t) p⟫_ℝ) =ᵐ[volume]
      (A.integrationCell i).indicator (fun p =>
        Real.sqrt (linkChartMetric (A.param i) p).det * f ((A.param i) p)) := by
    filter_upwards [hU t, hV t] with p hu hv
    rw [hu, hv]
    have hzero (w : hmSphere → Vec 3) : hmWeightedJet A w t p =
        (A.integrationCell i).indicator (fun q =>
          Real.sqrt (Real.sqrt (linkChartMetric (A.param i) q).det) • w ((A.param i) q)) p := by
      change (A.integrationCell i).indicator (fun q =>
        Real.sqrt (Real.sqrt (linkChartMetric (A.param i) q).det) •
          hmTangentFrameJet (A.param i) w 0 Fin.elim0 q) p = _
      simp only [hmTangentFrameJet, hmChartJet, Fin.prod_univ_zero, one_smul, Fintype.sum_unique]
    rw [hzero, hzero]
    by_cases hp : p ∈ A.integrationCell i
    · simp only [Set.indicator_of_mem hp, real_inner_smul_left, real_inner_smul_right, f,
        ← mul_assoc, ← pow_two, Real.sq_sqrt (Real.sqrt_nonneg _)]
    · simp only [Set.indicator_of_notMem hp, inner_zero_left]
  exact (integral_congr_ae he).trans (integral_indicator hS)

end

end Schauder
