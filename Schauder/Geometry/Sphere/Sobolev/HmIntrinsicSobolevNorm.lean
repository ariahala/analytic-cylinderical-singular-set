import Schauder.Geometry.Link.Charts.LinkIntrinsicAtlas
import Schauder.Geometry.Link.Sobolev.LinkFullCompactChartCoordinateJetL2
import Schauder.Geometry.Sphere.Sobolev.HmSmoothSobolevRealization
import Schauder.Geometry.Sphere.Sobolev.HmWeightedJetNormParseval

/-! The norm of a represented smooth tangent jet is the intrinsic
covariant Sobolev norm and is independent of the regular atlas. -/

namespace Schauder

open Filter MeasureTheory Bundle
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology

open private integral_compactJet_cells from Schauder.Geometry.Link.Sobolev.LinkFullCompactChartCoordinateJetL2

noncomputable section

/-- A chartwise smooth sphere field remains smooth in the combined atlas. -/
theorem LinkAtlas.contDiffOn_append_hmSmoothTangentField
    (A B : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (hu : ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
      (fun p => u ((A.param i) p)) (A.param i).source)
    (i : Fin (A.append B).count) (m : ℕ) :
    ContDiffOn ℝ m (fun p => u ((A.append B).param i p)) ((A.append B).param i).source := by
  intro p hp
  let x := (A.append B).param i
  obtain ⟨j, hj⟩ := A.covers (x p)
  let e := A.param j
  have htarget : (A.append B).param i p ∈
      ((A.append B).param (Fin.castAdd B.count j)).target := by
    simpa only [A.param_append_left B j] using hj
  have htransition : ContDiffAt ℝ m (fun q => e.symm (x q)) p := by
    simpa only [A.param_append_left B j] using
      (A.append B).contDiffAt_transition hp htarget m
  have hs : ContDiffAt ℝ m (fun q => u (e q)) (e.symm (x p)) :=
    (hu j m).contDiffAt (e.open_source.mem_nhds (e.map_target hj))
  refine ((hs.comp p htransition).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [x.continuousAt hp (e.open_target.mem_nhds hj)] with q hq
  change u (x q) = u (e (e.symm (x q)))
  rw [e.right_inv hq]

theorem LinkAtlas.contDiffOn_hmSmoothTangentField_other_atlas
    (A B : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (hu : ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
      (fun p => u ((A.param i) p)) (A.param i).source)
    (i : Fin B.count) (m : ℕ) :
    ContDiffOn ℝ m (fun p => u (B.param i p)) (B.param i).source := by
  simpa only [A.param_append_right B i] using
    A.contDiffOn_append_hmSmoothTangentField B u hu (Fin.natAdd A.count i) m

theorem LinkAtlas.hmTangentFrameJet_eq_for_other_atlas
    (A B : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
      (fun p => u ((A.param i) p)) (A.param i).source)
    (i : Fin A.count) (j : Fin B.count) {p q : Vec 2}
    (hp : p ∈ (A.param i).source) (hq : q ∈ (B.param j).source)
    (h : A.param i p = B.param j q) (k : ℕ) (a : Fin k → Fin 3) :
    hmTangentFrameJet (A.param i) u k a p = hmTangentFrameJet (B.param j) u k a q := by
  have hl : p ∈ ((A.append B).param (Fin.castAdd B.count i)).source := by
    simpa only [A.param_append_left B i] using hp
  have hr : q ∈ ((A.append B).param (Fin.natAdd A.count j)).source := by
    simpa only [A.param_append_right B j] using hq
  have he : (A.append B).param (Fin.castAdd B.count i) p =
      (A.append B).param (Fin.natAdd A.count j) q := by
    simpa only [A.param_append_left B i, A.param_append_right B j] using h
  simpa only [A.param_append_left B i, A.param_append_right B j] using
    (A.append B).hmTangentFrameJet_eq_on_overlap u htan
      (A.contDiffOn_append_hmSmoothTangentField B u hsmooth) _ _ hl hr he k a

/-- The covariant tensor contraction in the induced metric times the chart density. -/
def hmChartJetDensity (x : Vec 2 → hmSphere) (u : hmSphere → Vec 3)
    (j : ℕ) (p : Vec 2) : ℝ :=
  Real.sqrt (linkChartMetric x p).det *
    ∑ I : Fin j → Fin 2, ∑ J : Fin j → Fin 2,
      (∏ b : Fin j, (linkChartMetric x p)⁻¹ (I b) (J b)) *
        ⟪hmChartJet x u j p I, hmChartJet x u j p J⟫_ℝ

/-- The squared geometric Sobolev norm of the sphere field given by covariant jets. -/
def hmTangentSobolevNormSq (A : LinkAtlas 2 hmSphere) (s : ℕ) (u : hmSphere → Vec 3) : ℝ :=
  ∑ j : Fin (s + 1), ∑ i : Fin A.count,
    ∫ p in A.integrationCell i, hmChartJetDensity (A.param i) u j.val p

theorem norm_sq_hmSmoothTangentJet {s : ℕ} (A : LinkAtlas 2 hmSphere)
    (u : hmSphere → Vec 3) (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet A u t p) :
    ‖v‖ ^ 2 = hmTangentSobolevNormSq A s u := by
  let μ : Measure (Vec 2) := volume
  let W (t : LinkJetIndex A s) (p : Vec 2) := ‖hmWeightedJet A u t p‖ ^ 2
  have hW (t : LinkJetIndex A s) : (fun p => ‖(v t) p‖ ^ 2) =ᵐ[μ] W t :=
    (hv t).mono fun p hp => congrArg (fun x : Vec 3 => ‖x‖ ^ 2) hp
  have hi (t : LinkJetIndex A s) : Integrable (W t) μ := by
    have h : Integrable (fun p => ‖(v t) p‖ ^ 2) μ := by
      simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) (v t) (v t)
    exact h.congr (hW t)
  have hn (t : LinkJetIndex A s) : ‖v t‖ ^ 2 = ∫ p, W t p ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    exact integral_congr_ae (hW t)
  have hcell (j : Fin (s + 1)) (i : Fin A.count) :
      (∑ a : Fin j.val → Fin 3, ∫ p, W ⟨j, i, a⟩ p ∂μ) =
        ∫ p in A.integrationCell i, hmChartJetDensity (A.param i) u j.val p ∂μ := by
    rw [← integral_finsetSum Finset.univ (fun a _ => hi ⟨j, i, a⟩)]
    have he : (fun p => ∑ a : Fin j.val → Fin 3, W ⟨j, i, a⟩ p) =
        (A.integrationCell i).indicator (hmChartJetDensity (A.param i) u j.val) := by
      funext p
      by_cases hp : p ∈ A.integrationCell i
      · rw [Set.indicator_of_mem hp]
        exact A.sum_norm_sq_hmWeightedJet u j i p hp
      · rw [Set.indicator_of_notMem hp]
        refine Finset.sum_eq_zero fun a _ => ?_
        unfold W hmWeightedJet
        rw [Set.indicator_of_notMem hp, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [he, integral_indicator (A.measurableSet_integrationCell i)]
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  simp_rw [hn, hcell, hmTangentSobolevNormSq]
  rfl

private theorem sum_sq_hmTangentFrameJet_eq_integral {s : ℕ}
    (A : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3) (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet A u t p)
    (j : Fin (s + 1)) (a : Fin j.val → Fin 3) (F : hmSphere → Vec 3)
    (hF : Continuous F)
    (hchart : ∀ (i : Fin A.count) (p : Vec 2), p ∈ (A.param i).source →
      F ((A.param i) p) = hmTangentFrameJet (A.param i) u j.val a p) :
    (∑ i : Fin A.count, ‖v ⟨j, (i, a)⟩‖ ^ 2) =
      ∫ θ, ‖F θ‖ ^ 2 ∂A.riemannianVolume := by
  let f (θ : hmSphere) := ‖F θ‖ ^ 2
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
    (hF.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [integral_compactJet_cells A f hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  let t : LinkJetIndex A s := ⟨j, i, a⟩
  change ‖v t‖ ^ 2 = _
  have hS := A.measurableSet_integrationCell i
  rw [A.setIntegral_riemannianVolume_param_image hS (fun _ hp => hp.1)]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  have he : (fun p => ‖(v t) p‖ ^ 2) =ᵐ[volume]
      (A.integrationCell i).indicator (fun p =>
        Real.sqrt (linkChartMetric (A.param i) p).det * f ((A.param i) p)) := by
    filter_upwards [hv t] with p hp
    rw [hp]
    change ‖(A.integrationCell i).indicator (fun q =>
      Real.sqrt (Real.sqrt (linkChartMetric (A.param i) q).det) •
        hmTangentFrameJet (A.param i) u j.val a q) p‖ ^ 2 = _
    by_cases hmem : p ∈ A.integrationCell i
    · simp only [Set.indicator_of_mem hmem, ← hchart i p hmem.1, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), f]
    · simp only [Set.indicator_of_notMem hmem, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  exact (integral_congr_ae he).trans (integral_indicator hS)

/-- The represented jet norm is identical for any two regular sphere atlases. -/
theorem LinkAtlas.norm_hmSmoothTangentJet_eq_for_other_atlas {s : ℕ}
    (A B : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
      (fun p => u ((A.param i) p)) (A.param i).source)
    (vA : LinkJetL2 A s) (vB : LinkJetL2 B s)
    (hA : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (vA t) p = hmWeightedJet A u t p)
    (hB : ∀ t : LinkJetIndex B s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (vB t) p = hmWeightedJet B u t p) :
    ‖vA‖ = ‖vB‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨F, hF, hchart⟩ := A.exists_continuous_hmTangentFrameJet u htan hsmooth j.val a
  have hchartB (i : Fin B.count) (p : Vec 2) (hp : p ∈ (B.param i).source) :
      F ((B.param i) p) = hmTangentFrameJet (B.param i) u j.val a p := by
    let θ := (B.param i) p
    obtain ⟨k, hk⟩ := A.covers θ
    let q := (A.param k).symm θ
    have hq : q ∈ (A.param k).source := (A.param k).map_target hk
    have he : (A.param k) q = θ := (A.param k).right_inv hk
    rw [← show (A.param k) q = (B.param i) p from he, hchart k q hq]
    exact A.hmTangentFrameJet_eq_for_other_atlas B u htan hsmooth k i hq hp he j.val a
  rw [sum_sq_hmTangentFrameJet_eq_integral A u vA hA j a F hF hchart,
    sum_sq_hmTangentFrameJet_eq_integral B u vB hB j a F hF hchartB,
    A.riemannianVolume_eq_for_other_atlas B]

end

end Schauder
