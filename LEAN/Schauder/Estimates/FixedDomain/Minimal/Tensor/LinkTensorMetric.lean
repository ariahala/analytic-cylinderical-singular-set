import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorMetricFrame
import Mathlib.MeasureTheory.Function.Holder

/-! Multiplication by the parallel link metric on completed angular Sobolev spaces. -/

namespace Schauder

open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

open private contDiffAt_secondFormChartCoeff from
  Schauder.Geometry.Link.Jacobi.LinkSecondFormFrameSmooth

private theorem continuousOn_linkMetricFrameCoeff (A : LinkAtlas l Γ) (i : Fin A.count)
    (a : Fin 2 → Fin d) :
    ContinuousOn (fun p => linkMetricFrameCoeff A i p a) (A.param i).source := by
  let x := A.param i
  have h : ContinuousOn (fun p => ∑ I : Fin 2 → Fin l,
      (∏ b : Fin 2, projectedChartCoeff x p (I b) (a b)) *
        linkChartMetric x p (I 0) (I 1)) x.source := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    suffices hDiff : ContDiffAt ℝ 0 (fun r => ∑ I : Fin 2 → Fin l,
      (∏ b : Fin 2, projectedChartCoeff x r (I b) (a b)) *
        linkChartMetric x r (I 0) (I 1)) p from hDiff.continuousAt
    simp_rw [Fin.prod_univ_two]
    apply ContDiffAt.sum
    intro I _
    have hc (b : Fin l) (e : Fin d) :
        ContDiffAt ℝ 0 (fun r => projectedChartCoeff x r b e) p :=
      contDiffAt_secondFormChartCoeff A i hp 0 (A.contDiffAt_linkChartVector hp 0) b e
    have hg : ContDiffAt ℝ 0 (fun r => linkChartMetric x r (I 0) (I 1)) p :=
      (A.contDiffAt_linkChartVector hp 0 (I 0)).inner ℝ
        (A.contDiffAt_linkChartVector hp 0 (I 1))
    exact ((hc (I 0) (a 0)).mul (hc (I 1) (a 1))).mul hg
  exact h.congr fun p hp => (linkMetricFrameCoeff_eq_sum A hp a).symm

private theorem norm_linkMetricFrameCoeff_le (A : LinkAtlas l Γ) (i : Fin A.count)
    (p : Vec l) (a : Fin 2 → Fin d) : ‖linkMetricFrameCoeff A i p a‖ ≤ 1 := by
  let θ := (A.param i) p
  have hv (b : Fin d) : ‖(projectedTangentCoord θ b).val‖ ≤ 1 := by
    change ‖(linkTangentFiber Γ θ).orthogonalProjectionOnto (EuclideanSpace.single b 1)‖ ≤ 1
    exact ((linkTangentFiber Γ θ).norm_orthogonalProjectionOnto_apply_le _).trans_eq (by simp)
  change ‖⟪(projectedTangentCoord θ (a 0)).val, (projectedTangentCoord θ (a 1)).val⟫_ℝ‖ ≤ 1
  refine (norm_inner_le_norm _ _).trans ?_
  exact (mul_le_mul (hv (a 0)) (hv (a 1)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem memLp_cellMetric (A : LinkAtlas l Γ) (i : Fin A.count) (a : Fin 2 → Fin d) :
    MemLp ((A.integrationCell i).indicator (fun p => linkMetricFrameCoeff A i p a)) ⊤
      (volume : Measure (Vec l)) := by
  have hS := A.measurableSet_integrationCell i
  have hsub : A.integrationCell i ⊆ (A.param i).source := fun _ hp => hp.1
  have hcont := (continuousOn_linkMetricFrameCoeff A i a).mono hsub
  apply memLp_top_of_bound ((aestronglyMeasurable_indicator_iff hS).2 (hcont.aestronglyMeasurable hS)) 1
  exact Filter.Eventually.of_forall fun p => by
    by_cases hp : p ∈ A.integrationCell i
    · rw [Set.indicator_of_mem hp]
      exact norm_linkMetricFrameCoeff_le A i p a
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact zero_le_one

private def cellMetric (A : LinkAtlas l Γ) (i : Fin A.count) (a : Fin 2 → Fin d) :
    Lp ℝ ⊤ (volume : Measure (Vec l)) :=
  (memLp_cellMetric A i a).toLp _

private theorem norm_cellMetric_le (A : LinkAtlas l Γ) (i : Fin A.count) (a : Fin 2 → Fin d) :
    ‖cellMetric A i a‖ ≤ 1 := by
  have hbound : ∀ᵐ p ∂(volume : Measure (Vec l)), ‖cellMetric A i a p‖ ≤ 1 := by
    filter_upwards [(memLp_cellMetric A i a).coeFn_toLp] with p hp
    change cellMetric A i a p =
      (A.integrationCell i).indicator (fun r => linkMetricFrameCoeff A i r a) p at hp
    rw [hp]
    by_cases hmem : p ∈ A.integrationCell i
    · rw [Set.indicator_of_mem hmem]
      exact norm_linkMetricFrameCoeff_le A i p a
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact zero_le_one
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound hbound)

private def metricJetIndexEquiv (A : LinkAtlas l Γ) (s : ℕ) :
    LinkTensorJetIndex A 2 s ≃ LinkJetIndex A s × (Fin 2 → Fin d) where
  toFun t :=
    (⟨t.1, (t.2.1, ((linkMetricArgsEquiv t.1.val (Fin d)).symm t.2.2).1)⟩,
      ((linkMetricArgsEquiv t.1.val (Fin d)).symm t.2.2).2)
  invFun t := ⟨t.1.1, (t.1.2.1, linkMetricArgsEquiv t.1.1.val (Fin d) (t.1.2.2, t.2))⟩
  left_inv := by
    rintro ⟨j, i, a⟩
    exact congrArg (fun b => (⟨j, (i, b)⟩ : LinkTensorJetIndex A 2 s))
      ((linkMetricArgsEquiv j.val (Fin d)).apply_symm_apply a)
  right_inv := by
    rintro ⟨⟨j, i, a⟩, b⟩
    exact congrArg (fun v => ((⟨j, (i, v.1)⟩ : LinkJetIndex A s), v.2))
      ((linkMetricArgsEquiv j.val (Fin d)).symm_apply_apply (a, b))

private def metricJetAmbientLinearMap (A : LinkAtlas l Γ) (s : ℕ) :
    LinkJetL2 A s →ₗ[ℝ] LinkTensorJetL2 A 2 s where
  toFun u := WithLp.toLp 2 fun t =>
    cellMetric A t.2.1 (metricJetIndexEquiv A s t).2 • u (metricJetIndexEquiv A s t).1
  map_add' u v := by
    apply PiLp.ext
    intro t
    exact Lp.add_smul _ _ _
  map_smul' c u := by
    apply PiLp.ext
    intro t
    exact (Lp.smul_comm c _ _).symm

private theorem norm_metricJetAmbientLinearMap_apply_le (A : LinkAtlas l Γ) (s : ℕ)
    (u : LinkJetL2 A s) : ‖metricJetAmbientLinearMap A s u‖ ≤ (d : ℝ) * ‖u‖ := by
  let e := metricJetIndexEquiv A s
  have hnorm (t : LinkTensorJetIndex A 2 s) :
      ‖metricJetAmbientLinearMap A s u t‖ ≤ ‖u (e t).1‖ := by
    change ‖(cellMetric A t.2.1 (e t).2 • u (e t).1 : Lp (Vec d) 2 volume)‖ ≤ _
    exact (Lp.norm_smul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_cellMetric_le A t.2.1 (e t).2))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2 _ (metricJetAmbientLinearMap A s u)]
  calc
    _ ≤ ∑ t : LinkTensorJetIndex A 2 s, ‖u (e t).1‖ ^ 2 :=
      Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm t) _
    _ = ∑ t : LinkJetIndex A s × (Fin 2 → Fin d), ‖u t.1‖ ^ 2 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, mul_pow, PiLp.norm_sq_eq_of_L2 _ u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]

private def metricJetAmbientCLM (A : LinkAtlas l Γ) (s : ℕ) :
    LinkJetL2 A s →L[ℝ] LinkTensorJetL2 A 2 s :=
  (metricJetAmbientLinearMap A s).mkContinuous d (norm_metricJetAmbientLinearMap_apply_le A s)

private theorem ae_metricJetAmbientCLM (A : LinkAtlas l Γ) (s : ℕ)
    (u : LinkJetL2 A s) (t : LinkTensorJetIndex A 2 s) :
    ∀ᵐ p ∂(volume : Measure (Vec l)), (metricJetAmbientCLM A s u t) p =
      (A.integrationCell t.2.1).indicator
        (fun x => linkMetricFrameCoeff A t.2.1 x (metricJetIndexEquiv A s t).2) p •
          u (metricJetIndexEquiv A s t).1 p := by
  let e := metricJetIndexEquiv A s
  let c := cellMetric A t.2.1 (e t).2
  filter_upwards [Lp.coeFn_lpSMul (r := 2) c (u (e t).1),
    (memLp_cellMetric A t.2.1 (e t).2).coeFn_toLp] with p hp hCoeff
  change ((c • u (e t).1 : Lp (Vec d) 2 volume) : Vec l → Vec d) p = _
  exact hp.trans (congrArg (· • u (e t).1 p) hCoeff)

private theorem metricJetAmbientCLM_mem (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) (v : LinkSobolev A s) :
    metricJetAmbientCLM A s v.val ∈ linkTensorSobolevSubspace A 2 s := by
  let L := metricJetAmbientCLM A s
  let C := linkTensorSobolevSubspace A 2 s
  have hspan : Submodule.span ℝ (smoothLinkJets A s) ≤ C.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro w ⟨u, hu⟩
    change L w ∈ C
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨metricNormalTensor u.val, ?_, ?_⟩
    · intro i j I
      have hg : ContDiffOn ℝ j (fun p => linkChartMetric (A.param i) p (I 0) (I 1))
          (A.param i).source := by
        intro p hp
        exact (((A.contDiffAt_linkChartVector hp j (I 0)).inner ℝ
          (A.contDiffAt_linkChartVector hp j (I 1))).contDiffWithinAt)
      exact (hg.smul (u.property i j)).congr fun p hp =>
        linkTensorChartValue_metric A u.val hp I
    · intro t
      filter_upwards [ae_metricJetAmbientCLM A s w t, hu (metricJetIndexEquiv A s t).1] with p hLp hU
      change metricJetAmbientCLM A s w t p = weightedLinkTensorJet A (metricNormalTensor u.val) t p
      rw [hLp, hU, weightedLinkTensorJet_metric A hsphere u]
      by_cases hp : p ∈ A.integrationCell t.2.1
      · rw [Set.indicator_of_mem hp]
        rfl
      · simp only [metricJetIndexEquiv, Equiv.coe_fn_mk, weightedJetComponent,
          Set.indicator_of_notMem hp, smul_zero]
  have hclosed : IsClosed (C.comap L.toLinearMap : Set (LinkJetL2 A s)) :=
    isClosed_closure.preimage L.continuous
  exact (Submodule.topologicalClosure_minimal _ hspan hclosed) v.property

/-- The parallel metric tensor acts continuously at the same Sobolev order. -/
def metricLinkTensorCLM (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) :
    LinkSobolev A s →L[ℝ] LinkTensorSobolev A 2 s :=
  ((metricJetAmbientCLM A s).comp (linkSobolevSubspace A s).subtypeL).codRestrict
    (linkTensorSobolevSubspace A 2 s) (metricJetAmbientCLM_mem A hsphere s)

theorem norm_metricLinkTensorCLM_le (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) :
    ‖metricLinkTensorCLM A hsphere s‖ ≤ (d : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _)
  intro u
  exact norm_metricJetAmbientLinearMap_apply_le A s u.val

theorem linkTensorValueComponent_metricLinkTensorCLM (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {s : ℕ} (u : LinkSobolev A s)
    (i : Fin A.count) (a : Fin 2 → Fin d) :
    ∀ᵐ p ∂(volume : Measure (Vec l)), p ∈ A.integrationCell i →
      linkTensorValueComponent A (metricLinkTensorCLM A hsphere s u) i a p =
        ⟪(projectedTangentCoord ((A.param i) p) (a 0)).val,
          (projectedTangentCoord ((A.param i) p) (a 1)).val⟫_ℝ •
            linkJetComponent A u 0 (Nat.zero_le s) i Fin.elim0 p := by
  let t : LinkTensorJetIndex A 2 s := ⟨⟨0, Nat.zero_lt_succ s⟩, (i, a)⟩
  have hder : ((linkMetricArgsEquiv 0 (Fin d)).symm a).1 = Fin.elim0 :=
    funext fun b => Fin.elim0 b
  have hmet : ((linkMetricArgsEquiv 0 (Fin d)).symm a).2 = a := by
    funext b
    change a (linkMetricSlotEquiv 0 (.inr b)) = a b
    congr 1
    apply Fin.ext
    exact Nat.zero_add _
  filter_upwards [ae_metricJetAmbientCLM A s u.val t] with p hp hmem
  change _ = _ at hp
  rw [show (metricJetIndexEquiv A s t).2 = a from hmet, Set.indicator_of_mem hmem,
    show (metricJetIndexEquiv A s t).1 = ⟨⟨0, Nat.zero_lt_succ s⟩, (i, Fin.elim0)⟩ from
      congrArg (fun b => (⟨⟨0, Nat.zero_lt_succ s⟩, (i, b)⟩ : LinkJetIndex A s)) hder] at hp
  exact hp

end

end Schauder
