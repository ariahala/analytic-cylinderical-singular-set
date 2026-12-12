import Mathlib.Analysis.Normed.Operator.Extend
import Schauder.Geometry.Sphere.Sobolev.HmCompactTangentDerivativeL2
import Schauder.Geometry.Sphere.Sobolev.HmWeightedJetLinearity

/-! Recovery of local coordinate jets and their derivatives from the
completed tangent Sobolev jets. -/

namespace Schauder

open Filter MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

noncomputable section

private abbrev HmSmoothField (A : LinkAtlas 2 hmSphere) :=
  {u : hmSphere → Vec 3 // (∀ θ, ⟪u θ, θ.val⟫_ℝ = 0) ∧
    ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m (fun p => u ((A.param i) p))
      (A.param i).source}

private def combineHmSmoothField (A : LinkAtlas 2 hmSphere) (a b : ℝ)
    (u v : HmSmoothField A) : HmSmoothField A := by
  refine ⟨fun θ => a • u.val θ + b • v.val θ, ?_, ?_⟩
  · intro θ
    simp only [inner_add_left, real_inner_smul_left, u.property.1 θ, v.property.1 θ,
      mul_zero, add_zero]
  · intro i m
    exact ((u.property.2 i m).const_smul a).add ((v.property.2 i m).const_smul b)

set_option maxHeartbeats 1000000 in
private theorem exists_hmLocalJetCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : LinkAtlas 2 hmSphere) (s : ℕ) (K : Set (Vec 2))
    (Q : HmSmoothField A → Vec 2 → E) (C : ℝ≥0)
    (hQ : ∀ (a b : ℝ) u v, ∀ᵐ p ∂((volume : Measure (Vec 2)).restrict K),
      Q (combineHmSmoothField A a b u v) p = a • Q u p + b • Q v p)
    (hbound : ∀ (u : HmSmoothField A) (v : LinkJetL2 A s),
      (∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet A u.val t p) →
      eLpNorm (Q u) 2 ((volume : Measure (Vec 2)).restrict K) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖) :
    ∃ T : ↥(hmTangentSobolevSubspace A s) →L[ℝ] Lp E 2 ((volume : Measure (Vec 2)).restrict K),
      ∀ (v : ↥(hmTangentSobolevSubspace A s)) (u : HmSmoothField A),
        (∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
          (v.val t) p = hmWeightedJet A u.val t p) →
        ∀ᵐ p ∂((volume : Measure (Vec 2)).restrict K), (T v) p = Q u p := by
  classical
  let V := LinkJetL2 A s
  let μ := (volume : Measure (Vec 2)).restrict K
  let W := Lp (E) 2 μ
  let Rep (x : V) (u : HmSmoothField A) : Prop :=
    ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (x t) p = hmWeightedJet A u.val t p
  have hfinite (x : V) : (C : ℝ≥0∞) * ENNReal.ofReal ‖x‖ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hmem (x : V) (u : HmSmoothField A) (hu : Rep x u) : MemLp (Q u) 2 μ :=
    (hbound u x hu).trans_lt (lt_top_iff_ne_top.mpr (hfinite x))
  let cls (x : V) (u : HmSmoothField A) (hu : Rep x u) : W :=
    (hmem x u hu).toLp (Q u)
  have hcls (x : V) (u : HmSmoothField A) (hu : Rep x u) :
      ∀ᵐ p ∂μ, (cls x u hu) p = Q u p :=
    MemLp.coeFn_toLp (hmem x u hu)
  have hnorm (x : V) (u : HmSmoothField A) (hu : Rep x u) :
      ‖cls x u hu‖ ≤ (C : ℝ) * ‖x‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hcls x u hu)]
    have h := ENNReal.toReal_mono (hfinite x) (hbound u x hu)
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (norm_nonneg x)] using h
  have hrep (a b : ℝ) (x y : V) (u v : HmSmoothField A)
      (hu : Rep x u) (hv : Rep y v) : Rep (a • x + b • y) (combineHmSmoothField A a b u v) := by
    intro t
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    filter_upwards [Lp.coeFn_add (a • x t) (b • y t), Lp.coeFn_smul a (x t),
      Lp.coeFn_smul b (y t), hu t, hv t] with p hadd ha hb hpu hpv
    simp only [Pi.add_apply] at hadd
    simp only [Pi.smul_apply] at ha hb
    rw [hadd, ha, hb, hpu, hpv]
    exact (hmWeightedJet_linear_combination A u.val v.val u.property.2 v.property.2 a b t p).symm
  have hlinear (a b : ℝ) (x y : V) (u v : HmSmoothField A)
      (hu : Rep x u) (hv : Rep y v) :
      cls (a • x + b • y) (combineHmSmoothField A a b u v) (hrep a b x y u v hu hv) =
        a • cls x u hu + b • cls y v hv := by
    apply Lp.ext
    filter_upwards [hcls _ _ (hrep a b x y u v hu hv), hQ a b u v,
      Lp.coeFn_add (a • cls x u hu) (b • cls y v hv),
      Lp.coeFn_smul a (cls x u hu), Lp.coeFn_smul b (cls y v hv),
      hcls x u hu, hcls y v hv] with p hcomb hjet hadd ha hb hpu hpv
    simp only [Pi.add_apply] at hadd
    simp only [Pi.smul_apply] at ha hb
    rw [hcomb, hjet, hadd, ha, hb, hpu, hpv]
  have hindep (x : V) (u v : HmSmoothField A) (hu : Rep x u) (hv : Rep x v) :
      cls x u hu = cls x v hv := by
    let z := cls ((1 : ℝ) • x + (-1 : ℝ) • x) (combineHmSmoothField A 1 (-1) u v)
      (hrep 1 (-1) x x u v hu hv)
    have hzle : ‖z‖ ≤ 0 := by
      have h := hnorm _ _ (hrep 1 (-1) x x u v hu hv)
      simpa only [one_smul, neg_smul, add_neg_cancel, norm_zero, mul_zero] using h
    have hz : z = 0 := norm_eq_zero.mp (le_antisymm hzle (norm_nonneg z))
    have hdiff : z = cls x u hu - cls x v hv := by
      simpa only [one_smul, neg_smul, sub_eq_add_neg] using hlinear 1 (-1) x x u v hu hv
    exact sub_eq_zero.mp (hdiff.symm.trans hz)

  let S : Submodule ℝ V := Submodule.span ℝ (hmSmoothTangentJets A s)
  have hspan : (S : Set V) = hmSmoothTangentJets A s := span_hmSmoothTangentJets_eq A s
  have hsmooth (x : S) : ∃ u : HmSmoothField A, Rep x.val u := by
    have hx : x.val ∈ (S : Set V) := x.property
    rw [hspan] at hx
    obtain ⟨u, hut, hus, hu⟩ := hx
    exact ⟨⟨u, hut, hus⟩, hu⟩
  let u₀ (x : S) := Classical.choose (hsmooth x)
  have hu₀ (x : S) : Rep x.val (u₀ x) := Classical.choose_spec (hsmooth x)
  let f (x : S) : W := cls x.val (u₀ x) (hu₀ x)
  have hf (x : S) (u : HmSmoothField A) (hu : Rep x.val u) :
      f x = cls x.val u hu :=
    hindep x.val (u₀ x) u (hu₀ x) hu
  have hflinear (a b : ℝ) (x y : S) :
      f (a • x + b • y) = a • f x + b • f y := by
    exact (hf (a • x + b • y) (combineHmSmoothField A a b (u₀ x) (u₀ y))
      (hrep a b x.val y.val (u₀ x) (u₀ y) (hu₀ x) (hu₀ y))).trans
        (hlinear a b x.val y.val (u₀ x) (u₀ y) (hu₀ x) (hu₀ y))
  let F₀ : S →ₗ[ℝ] W :=
    { toFun := f
      map_add' := fun x y => by simpa only [one_smul] using hflinear 1 1 x y
      map_smul' := fun a x => by
        change f (a • x) = a • f x
        simpa only [zero_smul, add_zero] using hflinear a 0 x x }
  let F : S →L[ℝ] W :=
    F₀.mkContinuous (C : ℝ) (fun x => hnorm x.val (u₀ x) (hu₀ x))

  let e₀ : S →ₗ[ℝ] ↥(hmTangentSobolevSubspace A s) :=
    { toFun := fun x => ⟨x.val, by
        exact subset_closure x.property⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  let e : S →L[ℝ] ↥(hmTangentSobolevSubspace A s) := e₀.mkContinuous 1 (fun x => by
    change ‖x‖ ≤ 1 * ‖x‖
    rw [one_mul])
  have he : Isometry e := fun _ _ => rfl
  have hdense : DenseRange e := by
    intro v
    have hv : v.val ∈ closure (S : Set V) := v.property
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp hv ε hε
    exact ⟨e ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hdist⟩
  let T : ↥(hmTangentSobolevSubspace A s) →L[ℝ] W := F.extend e
  have hT (x : S) : T (e x) = F x := by
    first
    | exact F.extend_eq e hdense he.isUniformInducing x
    | exact F.extend_eq e hdense he.isInducing x
    | apply ContinuousLinearMap.extend_eq <;>
        first
        | exact hdense
        | exact he.isUniformInducing
        | exact he.isInducing
        | exact he
  refine ⟨T, ?_⟩
  intro v u hv
  let x : S := ⟨v.val, by
    change v.val ∈ (S : Set V)
    rw [hspan]
    exact ⟨u.val, u.property.1, u.property.2, hv⟩⟩
  have hex : e x = v := Subtype.ext rfl
  have hvalue : T v = cls x.val u hv := by
    calc
      T v = T (e x) := congrArg (fun y => T y) hex.symm
      _ = F x := hT x
      _ = cls x.val u hv := hf x u hv
  change ∀ᵐ p ∂μ, (T v) p = Q u p
  rw [hvalue]
  exact hcls x.val u hv

/-- Recover the unweighted coordinate jet on the whole compact chart piece. -/
theorem LinkAtlas.exists_hmCompactChartJetCLM {s j : ℕ} (A : LinkAtlas 2 hmSphere)
    (hj : j ≤ s) (i : Fin A.count) (I : Fin j → Fin 2)
    (K : Set (Vec 2)) (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ T : ↥(hmTangentSobolevSubspace A s) →L[ℝ] Lp (Vec 3) 2 ((volume : Measure (Vec 2)).restrict K),
      ∀ (v : ↥(hmTangentSobolevSubspace A s)) (u : hmSphere → Vec 3),
        (∀ θ, ⟪u θ, θ.val⟫_ℝ = 0) →
        (∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m (fun p => u ((A.param i) p))
          (A.param i).source) →
        (∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
          (v.val t) p = hmWeightedJet A u t p) →
        ∀ᵐ p ∂((volume : Measure (Vec 2)).restrict K), (T v) p = hmChartJet (A.param i) u j p I := by
  let Q (u : HmSmoothField A) := fun p => hmChartJet (A.param i) u.val j p I
  obtain ⟨C, hC⟩ := A.exists_eLpNorm_hmChartJet_le_on_compact hj i K hK hKi I
  obtain ⟨T, hT⟩ := exists_hmLocalJetCLM A s K Q C (by
    intro a b u v
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec 2))) hK.measurableSet] with p hp
    exact hmChartJet_linear_combination A u.val v.val u.property.2 v.property.2 a b i j (hKi hp) I)
    (fun u v hv => hC u.val u.property.1 u.property.2 v hv)
  exact ⟨T, fun v u hut hus hu => hT v ⟨u, hut, hus⟩ hu⟩

set_option synthInstance.maxHeartbeats 150000 in
/-- Recover the ordinary coordinate derivative using the next covariant jet order. -/
theorem LinkAtlas.exists_hmCompactChartJetDerivativeCLM
    (A : LinkAtlas 2 hmSphere) (i : Fin A.count) (j : ℕ) (I : Fin j → Fin 2)
    (K : Set (Vec 2)) (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ T : ↥(hmTangentSobolevSubspace A (j + 1)) →L[ℝ]
        Lp (Vec 2 →L[ℝ] Vec 3) 2 ((volume : Measure (Vec 2)).restrict K),
      ∀ (v : ↥(hmTangentSobolevSubspace A (j + 1))) (u : hmSphere → Vec 3),
        (∀ θ, ⟪u θ, θ.val⟫_ℝ = 0) →
        (∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m (fun p => u ((A.param i) p))
          (A.param i).source) →
        (∀ t : LinkJetIndex A (j + 1), ∀ᵐ p ∂(volume : Measure (Vec 2)),
          (v.val t) p = hmWeightedJet A u t p) →
        ∀ᵐ p ∂((volume : Measure (Vec 2)).restrict K),
          (T v) p = fderiv ℝ (fun q => hmChartJet (A.param i) u j q I) p := by
  let f (u : HmSmoothField A) := fun p => hmChartJet (A.param i) u.val j p I
  let Q (u : HmSmoothField A) := fderiv ℝ (f u)
  obtain ⟨C, hC⟩ := A.exists_eLpNorm_fderiv_hmChartJet_le_on_compact i K hK hKi j
  obtain ⟨T, hT⟩ := exists_hmLocalJetCLM A (j + 1) K Q C (by
    intro a b u v
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec 2))) hK.measurableSet] with p hp
    let U := (A.param i).source
    have hpU : p ∈ U := hKi hp
    have hnear := (A.param i).open_source.mem_nhds hpU
    have hgerm : f (combineHmSmoothField A a b u v) =ᶠ[𝓝 p] fun q => a • f u q + b • f v q := by
      filter_upwards [hnear] with q hq
      exact hmChartJet_linear_combination A u.val v.val u.property.2 v.property.2 a b i j hq I
    have hu : DifferentiableAt ℝ (f u) p :=
      ((A.contDiffOn_hmChartJet u.val u.property.2 i j 1 I).contDiffAt hnear).differentiableAt
        one_ne_zero
    have hv : DifferentiableAt ℝ (f v) p :=
      ((A.contDiffOn_hmChartJet v.val v.property.2 i j 1 I).contDiffAt hnear).differentiableAt
        one_ne_zero
    have hd := (hu.hasFDerivAt.const_smul a).add (hv.hasFDerivAt.const_smul b)
    exact (hd.congr_of_eventuallyEq hgerm).fderiv)
    (fun u v hv => hC u.val u.property.1 u.property.2 v hv I)
  exact ⟨T, fun v u hut hus hu => hT v ⟨u, hut, hus⟩ hu⟩

end

end Schauder
