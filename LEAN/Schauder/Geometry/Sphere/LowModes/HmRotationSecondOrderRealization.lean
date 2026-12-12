import Schauder.Geometry.Sphere.LowModes.HmTranslationSecondOrderRealization
import Schauder.Geometry.Sphere.LowModes.HmRotationParallelSecondJet
import Schauder.Geometry.Sphere.LowModes.HmRotationProjection
import Schauder.Geometry.Sphere.LowModes.HmLowJetsInTangentSobolev

namespace Schauder

open MeasureTheory
open scoped BigOperators ContDiff InnerProductSpace Topology

private noncomputable def rotationTwo_cross (v z : Vec 3) : Vec 3 :=
  WithLp.toLp 2
    (![v 1 * z 2 - v 2 * z 1, v 2 * z 0 - v 0 * z 2,
       v 0 * z 1 - v 1 * z 0] : Fin 3 → ℝ)

private theorem rotationTwo_cross_zero_right (v : Vec 3) :
    rotationTwo_cross v 0 = 0 := by
  ext j
  fin_cases j <;> simp [rotationTwo_cross]

private theorem rotationTwo_cross_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Set E} {f g : E → Vec 3}
    (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s) :
    ContDiffOn ℝ n (fun p => rotationTwo_cross (f p) (g p)) s := by
  have coord {h : E → Vec 3} (hh : ContDiffOn ℝ n h s) (j : Fin 3) :
      ContDiffOn ℝ n (fun p => h p j) s := by
    let L : Vec 3 →ₗ[ℝ] ℝ :=
      { toFun := fun v => v j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact L.toContinuousLinearMap.contDiff.comp_contDiffOn hh
  let F (p : E) : Fin 3 → ℝ :=
    ![f p 1 * g p 2 - f p 2 * g p 1, f p 2 * g p 0 - f p 0 * g p 2,
      f p 0 * g p 1 - f p 1 * g p 0]
  have hF : ContDiffOn ℝ n F s := by
    apply contDiffOn_pi.mpr
    intro j
    fin_cases j
    · exact ((coord hf 1).mul (coord hg 2)).sub ((coord hf 2).mul (coord hg 1))
    · exact ((coord hf 2).mul (coord hg 0)).sub ((coord hf 0).mul (coord hg 2))
    · exact ((coord hf 0).mul (coord hg 1)).sub ((coord hf 1).mul (coord hg 0))
  let A : (Fin 3 → ℝ) →ₗ[ℝ] Vec 3 :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact A.toContinuousLinearMap.contDiff.comp_contDiffOn hF

private theorem rotationTwo_cross_continuous :
    Continuous (fun z : Vec 3 × Vec 3 => rotationTwo_cross z.1 z.2) := by
  have h₁ : ContDiffOn ℝ 1 (fun z : Vec 3 × Vec 3 => z.1) Set.univ :=
    contDiff_fst.contDiffOn
  have h₂ : ContDiffOn ℝ 1 (fun z : Vec 3 × Vec 3 => z.2) Set.univ :=
    contDiff_snd.contDiffOn
  exact continuousOn_univ.mp (rotationTwo_cross_contDiffOn h₁ h₂).continuousOn

private noncomputable def rotationTwo_linear (θ : hmSphere) : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun v := hmRotationMode v θ
  map_add' v w := by
    ext j
    fin_cases j <;> simp [hmRotationMode, PiLp.add_apply] <;> ring
  map_smul' c v := by
    ext j
    fin_cases j <;> simp [hmRotationMode, PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem rotationTwo_unit (θ : hmSphere) : ‖θ.val‖ = 1 := by
  simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property

private theorem rotationTwo_tangent (v : Vec 3) (θ : hmSphere) :
    ⟪hmRotationMode v θ, θ.val⟫_ℝ = 0 := by
  let w := hmRotationMode v θ
  have h₀ : w 0 = v 1 * θ.val 2 - v 2 * θ.val 1 := rfl
  have h₁ : w 1 = v 2 * θ.val 0 - v 0 * θ.val 2 := rfl
  have h₂ : w 2 = v 0 * θ.val 1 - v 1 * θ.val 0 := rfl
  change ⟪w, θ.val⟫_ℝ = 0
  simp only [PiLp.inner_apply, Fin.sum_univ_three, h₀, h₁, h₂, Real.inner_apply]
  ring

private theorem rotationTwo_norm_le (v : Vec 3) (θ : hmSphere) :
    ‖hmRotationMode v θ‖ ≤ ‖v‖ := by
  let w := hmRotationMode v θ
  have h₀ : w 0 = v 1 * θ.val 2 - v 2 * θ.val 1 := rfl
  have h₁ : w 1 = v 2 * θ.val 0 - v 0 * θ.val 2 := rfl
  have h₂ : w 2 = v 0 * θ.val 1 - v 1 * θ.val 0 := rfl
  have hcoords (y : Vec 3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
    ring
  have hsq : ‖w‖ ^ 2 + ⟪v, θ.val⟫_ℝ ^ 2 = ‖v‖ ^ 2 * ‖θ.val‖ ^ 2 := by
    rw [hcoords w, hcoords v, hcoords θ.val, h₀, h₁, h₂]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
    ring
  rw [rotationTwo_unit θ, one_pow, mul_one] at hsq
  change ‖w‖ ≤ ‖v‖
  by_contra! h
  have hpos := mul_pos (sub_pos.mpr h)
    (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (norm_nonneg v) h) (norm_nonneg v))
  nlinarith only [hpos, hsq, sq_nonneg ⟪v, θ.val⟫_ℝ]

private theorem rotationTwo_translation_tangent (c : Vec 3) (θ : hmSphere) :
    ⟪hmTangentProjection θ c, θ.val⟫_ℝ = 0 := by
  have hself : ⟪θ.val, θ.val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, rotationTwo_unit θ, one_pow]
  simp only [hmTangentProjection, inner_sub_left, real_inner_smul_left,
    hself, mul_one, sub_self]

private theorem rotationTwo_translation_smooth (P : LinkAtlas 2 hmSphere)
    (c : Vec 3) (i : Fin P.count) (n : ℕ) :
    ContDiffOn ℝ n (fun p => hmTangentProjection ((P.param i) p) c)
      (P.param i).source := by
  have hz := P.smooth_param i n
  have hc : ContDiffOn ℝ n (fun _ : Vec 2 => c) (P.param i).source := contDiffOn_const
  change ContDiffOn ℝ n (fun p =>
    c - ⟪c, ((P.param i) p).val⟫_ℝ • ((P.param i) p).val) (P.param i).source
  exact hc.sub ((hc.inner ℝ hz).smul hz)

private theorem rotationTwo_chartJet (P : LinkAtlas 2 hmSphere)
    (c : Vec 3) (i : Fin P.count) (k : Fin 3)
    {p : Vec 2} (hp : p ∈ (P.param i).source) (I : Fin k.val → Fin 2) :
    hmChartJet (P.param i) (hmRotationMode c) k.val p I =
      rotationTwo_linear ((P.param i) p)
        (hmChartJet (P.param i) (fun θ => hmTangentProjection θ c) k.val p I) := by
  let x := P.param i
  let u (θ : hmSphere) := hmTangentProjection θ c
  have hr : (fun θ => hmRotationMode (u θ) θ) = hmRotationMode c :=
    funext fun θ => hmRotationMode_tangentProjection θ c
  rw [← hr]
  obtain ⟨j, hj⟩ := k
  have hjcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hjcases with h | h | h
  · subst j
    rfl
  · subst j
    have hx : DifferentiableAt ℝ (fun q => (x q).val) p :=
      ((P.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).differentiableAt
        (by norm_num)
    have hu : DifferentiableAt ℝ (fun q => u (x q)) p :=
      ((rotationTwo_translation_smooth P c i 1).contDiffAt
        (x.open_source.mem_nhds hp)).differentiableAt (by norm_num)
    exact hmChartJet_one_rotate_tangent x u p hx hu (rotationTwo_translation_tangent c) I
  · subst j
    exact hmChartJet_two_rotate_tangent P i u (rotationTwo_translation_tangent c)
      (rotationTwo_translation_smooth P c i) hp I

/-- The frame contraction and chart weight commute with the fiber rotation. -/
private theorem rotationTwo_weightedJet (P : LinkAtlas 2 hmSphere)
    (c : Vec 3) (k : Fin 3) (i : Fin P.count) (b : Fin k.val → Fin 3) (p : Vec 2) :
    hmWeightedJet P (s := 2) (hmRotationMode c) ⟨k, (i, b)⟩ p =
      rotationTwo_cross
        (hmWeightedJet P (s := 2) (fun θ => hmTangentProjection θ c) ⟨k, (i, b)⟩ p)
        ((P.integrationCell i).indicator (fun q => ((P.param i) q).val) p) := by
  let x := P.param i
  let D := Real.sqrt (Real.sqrt (linkChartMetric x p).det)
  let C (I : Fin k.val → Fin 2) :=
    ∏ r : Fin k.val, projectedChartCoeff x p (I r) (b r)
  unfold hmWeightedJet
  by_cases hp : p ∈ P.integrationCell i
  · simp only [Set.indicator_of_mem hp]
    change D • (∑ I, C I • hmChartJet x (hmRotationMode c) k.val p I) =
      rotationTwo_linear (x p)
        (D • (∑ I, C I •
          hmChartJet x (fun θ => hmTangentProjection θ c) k.val p I))
    simp only [map_smul, map_sum]
    refine congrArg (fun v : Vec 3 => D • v) (Finset.sum_congr rfl fun I _ => ?_)
    exact congrArg (fun v : Vec 3 => C I • v) (rotationTwo_chartJet P c i k hp.1 I)
  · simp only [Set.indicator_of_notMem hp, rotationTwo_cross_zero_right]

set_option maxHeartbeats 1500000 in
private theorem rotationTwo_memLp (P : LinkAtlas 2 hmSphere) (c : Vec 3)
    (t : LinkJetIndex P 2)
    (ht : MemLp (hmWeightedJet P (fun θ => hmTangentProjection θ c) t)
      2 (volume : Measure (Vec 2))) :
    MemLp (hmWeightedJet P (hmRotationMode c) t) 2 (volume : Measure (Vec 2)) := by
  obtain ⟨k, i, b⟩ := t
  let μ : Measure (Vec 2) := volume
  let S := P.integrationCell i
  let z (p : Vec 2) : Vec 3 := ((P.param i) p).val
  let f := hmWeightedJet P (s := 2) (fun θ => hmTangentProjection θ c) ⟨k, (i, b)⟩
  let g := hmWeightedJet P (s := 2) (hmRotationMode c) ⟨k, (i, b)⟩
  have hS : MeasurableSet S := P.measurableSet_integrationCell i
  have hsource : S ⊆ (P.param i).source := fun _ hp => hp.1
  have hzSource : ContinuousOn z (P.param i).source :=
    (P.smooth_param i 1).continuousOn
  have hz : AEStronglyMeasurable z (μ.restrict S) :=
    (hzSource.mono hsource).aestronglyMeasurable hS
  have hzi : AEStronglyMeasurable (S.indicator z) μ := by
    first
    | exact (aestronglyMeasurable_indicator_iff hS).2 hz
    | exact hz.indicator hS
  have hf : AEStronglyMeasurable f μ := ht.aestronglyMeasurable
  have hpair : AEStronglyMeasurable (fun p => (f p, S.indicator z p)) μ := by
    first
    | exact hf.prodMk hzi
    | exact hf.prod_mk hzi
  have hEq : g = fun p => rotationTwo_cross (f p) (S.indicator z p) :=
    funext (rotationTwo_weightedJet P c k i b)
  have hgCross :
      AEStronglyMeasurable (fun p => rotationTwo_cross (f p) (S.indicator z p)) μ :=
    rotationTwo_cross_continuous.comp_aestronglyMeasurable hpair
  have hg : AEStronglyMeasurable g μ := hEq.symm ▸ hgCross
  have hbound : ∀ᵐ p ∂μ, ‖g p‖ ≤ ‖f p‖ := Filter.Eventually.of_forall fun p => by
    calc
      ‖g p‖ = ‖rotationTwo_cross (f p) (S.indicator z p)‖ :=
        congrArg (fun v : Vec 3 => ‖v‖) (congrFun hEq p)
      _ ≤ ‖f p‖ := by
        by_cases hp : p ∈ S
        · rw [Set.indicator_of_mem hp]
          exact rotationTwo_norm_le (f p) ((P.param i) p)
        · rw [Set.indicator_of_notMem hp, rotationTwo_cross_zero_right, norm_zero]
          exact norm_nonneg _
  have hfLp : MemLp f 2 μ := ht
  change MemLp g 2 μ
  first
  | exact hfLp.mono hg hbound
  | exact hfLp.norm.mono' hg hbound

theorem LinkAtlas.exists_hmRotation_tangentSobolev_two
    (P : LinkAtlas 2 hmSphere) (c : Vec 3) :
    ∃ u : ↥(hmTangentSobolevSubspace P 2),
      ∀ t : LinkJetIndex P 2, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (u.val t) p = hmWeightedJet P (hmRotationMode c) t p := by
  obtain ⟨v, _, hv⟩ := P.exists_hmTranslation_tangentSobolev_two c
  let r := hmRotationMode c
  have hLp (t : LinkJetIndex P 2) :
      MemLp (hmWeightedJet P r t) 2 (volume : Measure (Vec 2)) := by
    have hvLp : MemLp (fun p : Vec 2 => (v t) p) 2 (volume : Measure (Vec 2)) :=
      Lp.memLp (v t)
    apply rotationTwo_memLp P c t
    rw [memLp_iff, ← eLpNorm_congr_ae (hv t)]
    exact hvLp
  let w : LinkJetL2 P 2 :=
    WithLp.toLp 2 (fun t : LinkJetIndex P 2 => (hLp t).toLp (hmWeightedJet P r t))
  have hw (t : LinkJetIndex P 2) : ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (w t) p = hmWeightedJet P r t p := by
    change ∀ᵐ p ∂(volume : Measure (Vec 2)),
      ((hLp t).toLp (hmWeightedJet P r t)) p = hmWeightedJet P r t p
    exact (hLp t).coeFn_toLp
  have hsmooth (i : Fin P.count) (n : ℕ) :
      ContDiffOn ℝ n (fun p => r ((P.param i) p)) (P.param i).source := by
    have hc : ContDiffOn ℝ n (fun _ : Vec 2 => c) (P.param i).source := contDiffOn_const
    exact rotationTwo_cross_contDiffOn hc (P.smooth_param i n)
  have hwsub : w ∈ hmTangentSobolevSubspace P 2 := by
    unfold hmTangentSobolevSubspace
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨r, rotationTwo_tangent c, hsmooth, hw⟩
  exact ⟨⟨w, hwsub⟩, hw⟩

end Schauder
